/-
# Worked example — an orbit read in two frames: what survives a transformation

The figure every orbital-mechanics text draws has two planes in it: the **reference plane**
with its axes `X`, `Y`, `Z`, and the **orbit plane**, tilted by the inclination `i`, turned by
the longitude of the ascending node `Ω`, with periapsis at the argument `ω` from the node.
A state of the body has simple components in the orbit plane's own frame (the *perifocal*
frame: first axis to periapsis, third axis along the orbit normal) and different components
in the reference frame. The numbers survive any export and re-import; read in the wrong
frame they describe a different place.

The question this module answers is how far the calculus carries **frame identity** and
**provenance** through a computation, and in particular through one that has been optimized
(three rotations fused into one matrix) or parallelized (a trajectory cut into shards).
Each answer is a checked fact, and the limits are stated beside them.

## What is checked

  0. **Each orbit has its own frame kernel** (`orbitKernel`): the reference frame is
     inertial and the three other frames are each defined one turn from the next, in the
     manner of a SPICE frame kernel. The change between two frames is computed from the
     kernel (`toReference_eq`); no caller supplies a matrix.
  1. **The frame is part of the type of a reading**, so it cannot be taken from a row.
     Selecting a subset of a trajectory keeps the frame, whichever rows are dropped, the
     first one and all of them included (`subset_keeps_frame`). Adding a perifocal reading
     to a reference reading does not elaborate.
  2. **The three rotations are orthonormal and so is their composite**
     (`toReference_isOrthonormal`). The hypothesis of every invariance result is
     discharged from `cos² + sin² = 1`, not assumed.
  3. **Fusing the rotations is licensed**: reading in the reference frame at once gives
     the reading the three staged rotations give (`fused_eq_staged`), and reading back
     returns the reading, in either order (`there_and_back`, `back_and_there`).
  4. **What the model asserts does not move**: the squared radius and the squared speed are
     the same number in both frames (`radiusSq_invariant`, `speedSq_invariant`). **A
     component moves** (`height_moves`): on a polar orbit the body a quarter turn past
     periapsis has no third component in the orbit plane's frame and a third component of
     `1` in the reference frame. A component is therefore a `coordinate`, not a `scalar`,
     and is not carried to another frame as the squared radius is.
  5. **Sharding is licensed for a linear reduction, in one frame**: the resultant of a list
     of velocity increments, cut anywhere, reduced per shard and then changed of frame, is
     the resultant of the increments changed of frame one by one
     (`resultant_append`, `toFrameVector_resultant`). Shards read in different frames do not
     concatenate: the list is not well typed.
     **Workers configured with different elements do not pool**: two allocations with the
     same pooled sum have different reference resultants (`allocations_differ`), so nothing
     recovers the resultant from the pooled sum (`no_pooled_recovery`), and the two workers'
     readings, each in a frame of its own kernel, do not add.
     **In separate processes** the readings travel as a record that states the
     configuration of its kernel, and a worker configured otherwise cannot read it
     (`read_own`, `read_other_refused`). Two workers that count the node in opposite senses
     can read the same record and obtain opposite positions (`opposite_readings`). Stating
     the sense in the configuration distinguishes them (`read_tagged_iff`).
  6. **Provenance carries the frame when the node label does**: the provenance hypergraph is
     parametric in its kind labels, so a label may be the pair of a kind and a frame. The
     graph in which the reference position is derived by the frame-change step is well
     formed; the graph that relabels the perifocal position as a reference position by a
     plain wire is refused, and for the frame alone: the same wire to an output read in the
     perifocal frame is accepted (`relabelled`, `wired` below).

## What is not claimed

  * The theorems are stated at `ℝ`, the specification carrier; the laws they rest on hold
    over any commutative ring (`FrameLaws`). The same definitions run at `Float`, which is
    not a ring: there the fused matrix and the staged rotations agree only to rounding. That
    gap belongs to the uncertainty layer (numerical adequacy), not to the frame index.
  * A frame here is defined in a kernel as inertial or as a fixed rotation from another
    frame, with a shared origin (the primary focus). A frame that rotates with time, an
    origin that moves, and curvilinear coordinates are outside `FrameKernel`.
  * Two kernels are different types unless they are the same term, so within one program
    pooling needs the two workers' kernels to be the same term or proved equal.
  * The frame is an index of the type and is erased at run time. Between two programs the
    readings travel as a `FrameRecord`, which states the configuration of its kernel, its
    frame, its variance and its kind from the type (`exportRows`). `FrameRecord.read`
    refuses a record that states another configuration or frame (`read_other_refused`,
    `read_other_frame_refused`). The comparison is of configurations, here three angles
    given by rational cosines and sines, not of real matrices.
  * `FrameRecord.read` is the checked way in; it is not yet the only one. A reading can
    still be built from raw components with any frame declared, and the boundary audit
    does not report that for frames as it does for kinds. A record is as good as its
    writer: one not written by `FrameRecord.write` states what its author put in it.
  * Pairing a kind with a frame in a provenance label is authored in this example. It is
    one choice of the label type, not something the graph's checker knows about frames.
-/

module

public import PropertyKindCalculus.FrameReal
public import PropertyKindCalculus.Provenance
meta import PropertyKindCalculus.Provenance
meta import PropertyKindCalculus.Kind
meta import PropertyKindCalculus.Frame
-- Private scope only: the checks below reduce through bodies sealed in the core library.
import all PropertyKindCalculus.Frame
import all PropertyKindCalculus.Provenance

@[expose] public section Blanket

namespace PropertyKindCalculus.DimensionExamples.OrbitFrames

open PropertyKindCalculus
open Finset

/-! ## Four frames, one kernel for each orbit, and three kinds -/

/-- The four frames of the figure. Each orbit has its own four: see `orbitKernel`. -/
inductive OrbitFrame where
  /-- The orbit plane's own frame: first axis from the primary focus to periapsis, third axis
  along the orbit normal. -/
  | perifocal
  /-- First axis along the line of nodes, third axis along the orbit normal. -/
  | nodeInOrbitPlane
  /-- First axis along the line of nodes, third axis along the reference `Z`. -/
  | nodeInReferencePlane
  /-- The frame of the reference plane: the axes `X`, `Y`, `Z` of the figure. -/
  | reference
deriving DecidableEq, Repr

/-- Position relative to the primary focus. -/
def position : KindOfProperty := { id := "position", scale := .ratio }

/-- Velocity. -/
def velocity : KindOfProperty := { id := "velocity", scale := .ratio }

/-- The kind of `r · r`. -/
def area : KindOfProperty := { id := "area", scale := .ratio }

/-- The kind of `v · v`: twice the specific kinetic energy. -/
def specificEnergy : KindOfProperty := { id := "specific energy", scale := .ratio }

theorem hPosition : DifferenceKind position := .ofScale
theorem hVelocity : DifferenceKind velocity := .ofScale
theorem hRadiusSq : ProductKind position position area := .ofRatio _ _ _
theorem hSpeedSq : ProductKind velocity velocity specificEnergy := .ofRatio _ _ _

/-! ## The orbital elements, as three turns -/

/-- An angle, held as its cosine and sine. The third field is the only fact about the angle
the results below use. -/
structure Turn where
  /-- The cosine of the angle. -/
  cos : ℝ
  /-- The sine of the angle. -/
  sin : ℝ
  /-- The two lie on the unit circle. -/
  unit : cos * cos + sin * sin = 1

/-- The three angles of the figure that place the orbit plane's frame in the reference
frame. -/
structure Elements where
  /-- `Ω`, the longitude of the ascending node. -/
  node : Turn
  /-- `i`, the inclination. -/
  inclination : Turn
  /-- `ω`, the argument of periapsis. -/
  periapsis : Turn

/-- A turn about the third axis. -/
noncomputable def aboutThird {φ : Type} (f g : φ) (t : Turn) : FrameChange 3 ℝ f g :=
  FrameChange.aboutThird f g t.cos t.sin

/-- A turn about the first axis. -/
noncomputable def aboutFirst {φ : Type} (f g : φ) (t : Turn) : FrameChange 3 ℝ f g :=
  FrameChange.aboutFirst f g t.cos t.sin

theorem aboutThird_isOrthonormal {φ : Type} (f g : φ) (t : Turn) :
    (aboutThird f g t).IsOrthonormal :=
  FrameLaws.aboutThird_isOrthonormal f g t.unit

theorem aboutFirst_isOrthonormal {φ : Type} (f g : φ) (t : Turn) :
    (aboutFirst f g t).IsOrthonormal :=
  FrameLaws.aboutFirst_isOrthonormal f g t.unit

/-- **The frame kernel of the orbit with elements `e`**: the reference frame is inertial, and
each other frame is one turn from the next, as a SPICE frame kernel would define three
fixed-offset frames. The elements are part of the kernel, so they are part of every frame. -/
noncomputable def orbitKernel (e : Elements) : FrameKernel OrbitFrame 3 ℝ where
  definition
    | .perifocal => .fixedOffset .nodeInOrbitPlane (aboutThird _ _ e.periapsis)
    | .nodeInOrbitPlane => .fixedOffset .nodeInReferencePlane (aboutFirst _ _ e.inclination)
    | .nodeInReferencePlane => .fixedOffset .reference (aboutThird _ _ e.node)
    | .reference => .inertial
  depth := 3

/-- The perifocal frame of the orbit with elements `e`. -/
noncomputable def perifocal (e : Elements) : (orbitKernel e).Frame := ⟨.perifocal⟩

/-- The frame of that orbit with first axis on the line of nodes, in the orbit plane. -/
noncomputable def nodeInOrbitPlane (e : Elements) : (orbitKernel e).Frame := ⟨.nodeInOrbitPlane⟩

/-- The frame of that orbit with first axis on the line of nodes, in the reference plane. -/
noncomputable def nodeInReferencePlane (e : Elements) : (orbitKernel e).Frame :=
  ⟨.nodeInReferencePlane⟩

/-- The reference frame, as the kernel of the orbit with elements `e` defines it. -/
noncomputable def reference (e : Elements) : (orbitKernel e).Frame := ⟨.reference⟩

/-- Every frame of the kernel reaches the reference frame. -/
theorem orbitKernel_grounded (e : Elements) : (orbitKernel e).Grounded := by
  intro f
  cases f <;> simp [orbitKernel, FrameKernel.GroundedWithin]

/-! ## (2) The kernel is orthonormal, so every change computed from it is -/

theorem orbitKernel_isOrthonormal (e : Elements) : (orbitKernel e).IsOrthonormal := by
  intro f
  cases f
  · exact aboutThird_isOrthonormal _ _ _
  · exact aboutFirst_isOrthonormal _ _ _
  · exact aboutThird_isOrthonormal _ _ _
  · trivial

/-- An angle given exactly, by a rational cosine and sine, so that two angles can be
compared by a program. -/
structure ExactTurn where
  /-- The cosine of the angle. -/
  cos : ℚ
  /-- The sine of the angle. -/
  sin : ℚ
  /-- The two lie on the unit circle. -/
  unit : cos * cos + sin * sin = 1
deriving DecidableEq

/-- The angle, as the theorems hold it. -/
noncomputable def ExactTurn.turn (t : ExactTurn) : Turn :=
  ⟨t.cos, t.sin, by exact_mod_cast t.unit⟩

/-- **The configuration of an orbit's kernel**: its three angles, given exactly. This is
what a record of readings states its kernel by. -/
structure Configuration where
  /-- `Ω`, the longitude of the ascending node. -/
  node : ExactTurn
  /-- `i`, the inclination. -/
  inclination : ExactTurn
  /-- `ω`, the argument of periapsis. -/
  periapsis : ExactTurn
deriving DecidableEq

/-- The orbital elements a configuration gives. -/
noncomputable def Configuration.elements (c : Configuration) : Elements :=
  ⟨c.node.turn, c.inclination.turn, c.periapsis.turn⟩

/-- The frame kernel of the orbit configured by `c`. -/
noncomputable def kernelOf (c : Configuration) : FrameKernel OrbitFrame 3 ℝ :=
  orbitKernel c.elements

/-- **The change of frame the kernel computes** from the perifocal frame to the reference
frame. It is a function of the two frames; no caller supplies it. -/
noncomputable def toReference (e : Elements) :
    FrameChange 3 ℝ (perifocal e) (reference e) :=
  (orbitKernel e).change (perifocal e) (reference e)

theorem toReference_isOrthonormal (e : Elements) : (toReference e).IsOrthonormal :=
  change_isOrthonormal (orbitKernel_isOrthonormal e) _ _

/-- By `ω` about the orbit normal: the kernel's change is the turn it was defined with. -/
theorem change_byPeriapsis (e : Elements) :
    (orbitKernel e).change (perifocal e) (nodeInOrbitPlane e) = aboutThird _ _ e.periapsis :=
  change_fixedOffset (orbitKernel_isOrthonormal e) (orbitKernel_grounded e)
    (f := OrbitFrame.perifocal) rfl

/-- By `i` about the line of nodes. -/
theorem change_byInclination (e : Elements) :
    (orbitKernel e).change (nodeInOrbitPlane e) (nodeInReferencePlane e)
      = aboutFirst _ _ e.inclination :=
  change_fixedOffset (orbitKernel_isOrthonormal e) (orbitKernel_grounded e)
    (f := OrbitFrame.nodeInOrbitPlane) rfl

/-- By `Ω` about `Z`. -/
theorem change_byNode (e : Elements) :
    (orbitKernel e).change (nodeInReferencePlane e) (reference e) = aboutThird _ _ e.node :=
  change_fixedOffset (orbitKernel_isOrthonormal e) (orbitKernel_grounded e)
    (f := OrbitFrame.nodeInReferencePlane) rfl

/-- **The kernel's change is the library's three-turn matrix** through the same two
intermediate frames, the one the blueprint's figure of this example is drawn with at `Float`. -/
theorem toReference_eq (e : Elements) :
    toReference e
      = FrameChange.thirdFirstThird (perifocal e) (nodeInOrbitPlane e) (nodeInReferencePlane e)
          (reference e) e.node.cos e.node.sin e.inclination.cos e.inclination.sin
          e.periapsis.cos e.periapsis.sin := by
  have hK := orbitKernel_isOrthonormal e
  rw [toReference, ← change_comp hK (perifocal e) (nodeInReferencePlane e) (reference e),
    ← change_comp hK (perifocal e) (nodeInOrbitPlane e) (nodeInReferencePlane e),
    change_byNode, change_byInclination, change_byPeriapsis]
  rfl

/-! ## (3) Fusing the rotations is licensed, and the change can be undone -/

/-- **One matrix or three rotations: the same reading.** -/
theorem fused_eq_staged {k : KindOfProperty} (e : Elements)
    (x : InFrame (perifocal e) .vector k (Fin 3 → ℝ)) :
    InFrame.toFrameVector (reference e) x
      = InFrame.toFrameVector (reference e)
          (InFrame.toFrameVector (nodeInReferencePlane e)
            (InFrame.toFrameVector (nodeInOrbitPlane e) x)) := by
  have hK := orbitKernel_isOrthonormal e
  rw [toFrameVector_comp hK, toFrameVector_comp hK]

/-- **There and back.** Read in the reference frame and then in the perifocal frame again,
the reading is the one it was. -/
theorem there_and_back {k : KindOfProperty} (e : Elements)
    (x : InFrame (perifocal e) .vector k (Fin 3 → ℝ)) :
    InFrame.toFrameVector (perifocal e) (InFrame.toFrameVector (reference e) x) = x :=
  toFrameVector_roundTrip (orbitKernel_isOrthonormal e) _ x

/-- **Back and there.** The other order, from a reference reading. -/
theorem back_and_there {k : KindOfProperty} (e : Elements)
    (y : InFrame (reference e) .vector k (Fin 3 → ℝ)) :
    InFrame.toFrameVector (reference e) (InFrame.toFrameVector (perifocal e) y) = y :=
  toFrameVector_roundTrip (orbitKernel_isOrthonormal e) _ y

/-! ## (4) What does not move, and what does -/

/-- **The squared radius is the same number in both frames.** -/
theorem radiusSq_invariant (e : Elements)
    (r : InFrame (perifocal e) .vector position (Fin 3 → ℝ)) :
    (InFrame.normSq hRadiusSq (InFrame.toFrameVector (reference e) r)).components
      = (InFrame.normSq hRadiusSq r).components :=
  normSq_toFrameVector (orbitKernel_isOrthonormal e) _ hRadiusSq r

/-- **The squared speed is the same number in both frames.** -/
theorem speedSq_invariant (e : Elements)
    (v : InFrame (perifocal e) .vector velocity (Fin 3 → ℝ)) :
    (InFrame.normSq hSpeedSq (InFrame.toFrameVector (reference e) v)).components
      = (InFrame.normSq hSpeedSq v).components :=
  normSq_toFrameVector (orbitKernel_isOrthonormal e) _ hSpeedSq v

/-- A quarter turn. -/
noncomputable def quarter : Turn := ⟨0, 1, by norm_num⟩

/-- No turn. -/
noncomputable def none : Turn := ⟨1, 0, by norm_num⟩

/-- A polar orbit with its node on `X` and its periapsis on the node. -/
noncomputable def polar : Elements := ⟨none, quarter, none⟩

/-- A position in the orbit plane, read in the perifocal frame: the third component is
zero for every point of the orbit. -/
noncomputable def inOrbitPlane (e : Elements) (x y : ℝ) :
    InFrame (perifocal e) .vector position (Fin 3 → ℝ) :=
  ⟨⟨![x, y, 0]⟩⟩

/-- **A component moves.** On the polar orbit, the body a quarter turn past periapsis has
third component `0` in the perifocal frame and `1` in the reference frame. One position,
two frames. -/
theorem height_moves :
    (InFrame.toFrameVector (reference polar) (inOrbitPlane polar 0 1)).components 2
      ≠ (inOrbitPlane polar 0 1).components 2 := by
  have hl : (InFrame.toFrameVector (reference polar) (inOrbitPlane polar 0 1)).components 2
      = (1 : ℝ) := by
    rw [InFrame.toFrameVector_components]
    change (toReference polar).mulVec _ 2 = 1
    rw [toReference_eq, mulVec_eq_sum]
    simp [FrameChange.thirdFirstThird, polar,
      FrameChange.aboutThird, FrameChange.aboutFirst,
      quarter, none, inOrbitPlane, FrameChange.comp, Fin.sum_univ_succ,
      InFrame.components]
  rw [hl]
  simp [inOrbitPlane, InFrame.components]

/-! ### A coordinate does not travel as a scalar

A component of a position is one number, like the squared radius, but it is a coordinate of
its frame. The squared radius is carried to the reference frame unchanged; the perifocal
height is refused, where it used to be accepted and arrive as a reference-frame scalar with
no matrix applied. Heath Sanchez found that chain in review (pull request #142). -/

noncomputable example : InFrame (reference polar) .scalar area ℝ :=
  InFrame.toFrameScalar (InFrame.normSq hRadiusSq (inOrbitPlane polar 0 1))

noncomputable example : InFrame (perifocal polar) .coordinate position ℝ :=
  (inOrbitPlane polar 0 1).component 2

#check_failure
  (InFrame.toFrameScalar (g := reference polar) ((inOrbitPlane polar 0 1).component 2))

/-! ## (1) The frame is in the type — a subset cannot change it -/

/-- A trajectory: positions all read in the one frame `f`. -/
abbrev Trajectory {φ : Type} (f : φ) := List (InFrame f .vector position (Fin 3 → ℝ))

/-- **Write a trajectory of the orbit configured by `c`.** The record's configuration, frame,
variance and kind are the trajectory's type indices. No row is consulted for them. -/
noncomputable def exportRows (c : Configuration) {f : (kernelOf c).Frame} (t : Trajectory f) :
    FrameRecord Configuration OrbitFrame (Fin 3 → ℝ) :=
  FrameRecord.write kernelOf c t

/-- **A subset of the rows is stated in the frame, and under the configuration, of the
whole**, whichever rows the selection keeps. -/
theorem subset_keeps_frame (c : Configuration) {f : (kernelOf c).Frame}
    (keep : InFrame f .vector position (Fin 3 → ℝ) → Bool) (t : Trajectory f) :
    (exportRows c (t.filter keep)).frame = (exportRows c t).frame ∧
      (exportRows c (t.filter keep)).kernel = (exportRows c t).kernel := ⟨rfl, rfl⟩

/-- The empty selection too: there is no first row to take a frame from, and the record
still says `reference`. -/
example (c : Configuration) :
    (exportRows c ([] : Trajectory (⟨.reference⟩ : (kernelOf c).Frame))).frame = .reference :=
  rfl

/-- **Readings in two frames do not add.** The sum is not a wrong number; it is not an
expression. -/
example : True := by
  fail_if_success
    (have := fun (e : Elements) (rP : InFrame (perifocal e) .vector position (Fin 3 → ℝ))
        (rR : InFrame (reference e) .vector position (Fin 3 → ℝ)) => InFrame.add hPosition rP rR)
  trivial

/-- With the perifocal reading read in the reference frame, they do. -/
noncomputable example (e : Elements) (rP : InFrame (perifocal e) .vector position (Fin 3 → ℝ))
    (rR : InFrame (reference e) .vector position (Fin 3 → ℝ)) :
    InFrame (reference e) .vector position (Fin 3 → ℝ) :=
  InFrame.add hPosition (InFrame.toFrameVector (reference e) rP) rR

/-! ## (5) Sharding a linear reduction

A list of velocity increments, each read in the perifocal frame. Their resultant is a sum,
so it may be cut into shards and each shard reduced on its own worker. -/

/-- The resultant of a first reading and the readings after it, all in one frame. -/
noncomputable def resultant {φ : Type} {f : φ} {k : KindOfProperty} (hk : DifferenceKind k)
    (x : InFrame f .vector k (Fin 3 → ℝ)) (xs : List (InFrame f .vector k (Fin 3 → ℝ))) :
    InFrame f .vector k (Fin 3 → ℝ) :=
  xs.foldl (fun a b => InFrame.add hk a b) x

/-- **Cut anywhere.** The resultant over two shards is the second shard reduced onto the
resultant of the first. -/
theorem resultant_append {φ : Type} {f : φ} {k : KindOfProperty} (hk : DifferenceKind k)
    (x : InFrame f .vector k (Fin 3 → ℝ)) (xs ys : List (InFrame f .vector k (Fin 3 → ℝ))) :
    resultant hk x (xs ++ ys) = resultant hk (resultant hk x xs) ys := by
  rw [resultant, List.foldl_append]; rfl

/-- **Reduce then change frame, or change frame then reduce.** The change of frame is
linear, so it commutes with the reduction: a worker may reduce its shard in the perifocal
frame and hand over one reading. Every worker reads in `g` by the kernel's one change. -/
theorem toFrameVector_resultant {φ : Type} {K : FrameKernel φ 3 ℝ} {f : K.Frame} (g : K.Frame)
    {k : KindOfProperty} (hk : DifferenceKind k) (x : InFrame f .vector k (Fin 3 → ℝ))
    (xs : List (InFrame f .vector k (Fin 3 → ℝ))) :
    InFrame.toFrameVector g (resultant hk x xs)
      = resultant hk (InFrame.toFrameVector g x) (xs.map (InFrame.toFrameVector g)) := by
  induction xs generalizing x with
  | nil => simp only [resultant, List.foldl_nil, List.map_nil]
  | cons y ys ih =>
      simp only [resultant, List.foldl_cons, List.map_cons] at ih ⊢
      rw [← toFrameVector_add]
      exact ih _

/-- **Shards read in different frames do not concatenate.** -/
example : True := by
  fail_if_success
    (have := fun (e : Elements) (a : List (InFrame (perifocal e) .vector velocity (Fin 3 → ℝ)))
        (b : List (InFrame (reference e) .vector velocity (Fin 3 → ℝ))) => a ++ b)
  trivial

/-! ## (5b) Workers configured with different elements

The law above is about one kernel. Two workers given different orbital elements hold two
kernels, and each has a frame called perifocal. Pooling their readings before the change of
frame loses which worker read what, and no function of the pooled sum gives it back. -/

/-- The polar orbit with its node a quarter turn from `X`. -/
noncomputable def polarAtQuarter : Elements := ⟨quarter, quarter, none⟩

/-- The first worker's change takes `(a, 0, 0)` to `(a, 0, 0)`. -/
theorem toReference_polar (a : ℝ) : (toReference polar).mulVec ![a, 0, 0] = ![a, 0, 0] := by
  rw [toReference_eq]
  funext i
  fin_cases i <;>
    simp [mulVec_eq_sum, FrameChange.thirdFirstThird, polar, FrameChange.aboutThird,
      FrameChange.aboutFirst, quarter, none, FrameChange.comp, Fin.sum_univ_succ]

/-- The second worker's change takes `(a, 0, 0)` to `(0, a, 0)`. -/
theorem toReference_polarAtQuarter (a : ℝ) :
    (toReference polarAtQuarter).mulVec ![a, 0, 0] = ![0, a, 0] := by
  rw [toReference_eq]
  funext i
  fin_cases i <;>
    simp [mulVec_eq_sum, FrameChange.thirdFirstThird, polarAtQuarter, FrameChange.aboutThird,
      FrameChange.aboutFirst, quarter, none, FrameChange.comp, Fin.sum_univ_succ]

/-- **Two allocations with the same pooled sum and different resultants.** The workers hold
`(2v, v)` or `(v, 2v)` for `v = (1, 0, 0)`. Both pool to `(3, 0, 0)`; the reference resultants
are `(2, 1, 0)` and `(1, 2, 0)`. -/
theorem allocations_differ :
    (![2, 0, 0] + ![1, 0, 0] : Fin 3 → ℝ) = ![1, 0, 0] + ![2, 0, 0]
      ∧ (toReference polar).mulVec ![2, 0, 0] + (toReference polarAtQuarter).mulVec ![1, 0, 0]
          = ![2, 1, 0]
      ∧ (toReference polar).mulVec ![1, 0, 0] + (toReference polarAtQuarter).mulVec ![2, 0, 0]
          = ![1, 2, 0] := by
  rw [toReference_polar, toReference_polar, toReference_polarAtQuarter,
    toReference_polarAtQuarter]
  refine ⟨?_, ?_, ?_⟩
  · funext i; fin_cases i <;> norm_num
  · funext i; fin_cases i <;> simp
  · funext i; fin_cases i <;> simp

/-- **No recovery from the pooled sum**, linear or not: no function of `x + y` gives the
resultant of `x` read by the first worker and `y` read by the second. The general statement,
that recovery exists exactly when the two changes are equal, is `pooled_recovery_iff`. -/
theorem no_pooled_recovery :
    ¬ ∃ r : (Fin 3 → ℝ) → (Fin 3 → ℝ), ∀ x y : Fin 3 → ℝ,
        r (x + y) = (toReference polar).mulVec x + (toReference polarAtQuarter).mulVec y := by
  rintro ⟨r, hr⟩
  obtain ⟨hpool, h₁, h₂⟩ := allocations_differ
  have h := (hr ![2, 0, 0] ![1, 0, 0]).symm.trans ((congrArg r hpool).trans (hr _ _))
  rw [h₁, h₂] at h
  have h0 := congrFun h 0
  norm_num at h0

/-- **The types refuse the pooling.** The two workers' perifocal readings do not add: the
frames belong to different kernels, whatever the frames are called. -/
example : True := by
  fail_if_success
    (have := fun (x : InFrame (perifocal polar) .vector velocity (Fin 3 → ℝ))
        (y : InFrame (perifocal polarAtQuarter) .vector velocity (Fin 3 → ℝ)) =>
      InFrame.add hVelocity x y)
  trivial

/-- For any two sets of elements, not only these two. -/
example : True := by
  fail_if_success
    (have := fun (e₁ e₂ : Elements) (x : InFrame (perifocal e₁) .vector velocity (Fin 3 → ℝ))
        (y : InFrame (perifocal e₂) .vector velocity (Fin 3 → ℝ)) => InFrame.add hVelocity x y)
  trivial

/-- Nor do their shards concatenate. -/
example : True := by
  fail_if_success
    (have := fun (a : List (InFrame (perifocal polar) .vector velocity (Fin 3 → ℝ)))
        (b : List (InFrame (perifocal polarAtQuarter) .vector velocity (Fin 3 → ℝ))) => a ++ b)
  trivial

/-! ## (5c) Workers in separate processes

When the two workers do not meet in one program, the types of one do not reach the other:
what passes between them is a record. The record states the configuration of its kernel,
and reading it is a check against the reader's own. -/

/-- A quarter turn, exactly. -/
def exactQuarter : ExactTurn := ⟨0, 1, by norm_num⟩

/-- No turn, exactly. -/
def exactNone : ExactTurn := ⟨1, 0, by norm_num⟩

/-- The configuration of the first worker: `polar`. -/
def polarConfiguration : Configuration := ⟨exactNone, exactQuarter, exactNone⟩

/-- The configuration of the second worker: `polarAtQuarter`. -/
def polarAtQuarterConfiguration : Configuration := ⟨exactQuarter, exactQuarter, exactNone⟩

/-- The two configurations give the elements of the two workers above. -/
theorem configurations_elements :
    polarConfiguration.elements = polar ∧
      polarAtQuarterConfiguration.elements = polarAtQuarter := by
  simp [Configuration.elements, ExactTurn.turn, polarConfiguration,
    polarAtQuarterConfiguration, exactNone, exactQuarter, polar, polarAtQuarter, none, quarter]

/-- The two configurations differ, by the cosine of the node. -/
theorem configurations_differ : polarConfiguration ≠ polarAtQuarterConfiguration := by
  intro h
  have hc := congrArg (·.node.cos) h
  norm_num [polarConfiguration, polarAtQuarterConfiguration, exactNone, exactQuarter] at hc

/-- **A worker reads back its own record.** -/
theorem read_own (c : Configuration) {f : (kernelOf c).Frame} (t : Trajectory f) :
    FrameRecord.read kernelOf c f .vector position (exportRows c t) = some t :=
  FrameRecord.read_write kernelOf c t

/-- **The second worker cannot read the first worker's record as its own perifocal
readings**: the record states another configuration, though both call the frame perifocal. -/
theorem read_other_refused
    (t : Trajectory (⟨.perifocal⟩ : (kernelOf polarConfiguration).Frame)) :
    FrameRecord.read kernelOf polarAtQuarterConfiguration ⟨.perifocal⟩ .vector position
      (exportRows polarConfiguration t) = Option.none :=
  FrameRecord.read_of_kernel_ne kernelOf _ _ _ _ _ (show polarConfiguration ≠ _ from
    configurations_differ)

/-- Nor can a worker read its own perifocal record as reference readings. -/
theorem read_other_frame_refused (c : Configuration)
    (t : Trajectory (⟨.perifocal⟩ : (kernelOf c).Frame)) :
    FrameRecord.read kernelOf c ⟨.reference⟩ .vector position (exportRows c t) = Option.none :=
  FrameRecord.read_of_frame_ne kernelOf _ _ _ _ _
    (show OrbitFrame.perifocal ≠ OrbitFrame.reference by decide)

/-! ## (5d) One configuration, two interpretations

The record states the angles. It does not say which way to count the longitude of the
ascending node. Two programs can agree on every field and turn in opposite directions. -/

/-- Read a perifocal trajectory and express its positions in the reference frame. -/
noncomputable def readInReference (reader : Configuration → FrameKernel OrbitFrame 3 ℝ)
    (c : Configuration) (r : FrameRecord Configuration OrbitFrame (Fin 3 → ℝ)) :
    Option (List (Fin 3 → ℝ)) :=
  (FrameRecord.read reader c ⟨.perifocal⟩ .vector position r).map fun xs =>
    xs.map fun x => (InFrame.toFrameVector ⟨.reference⟩ x).components

/-- **Every interpretation accepts the export.** The reader applies its own change. -/
theorem readInReference_exportRows (reader : Configuration → FrameKernel OrbitFrame 3 ℝ)
    (c : Configuration) (t : Trajectory (⟨.perifocal⟩ : (kernelOf c).Frame)) :
    readInReference reader c (exportRows c t) =
      some (t.map fun x => ((reader c).change ⟨.perifocal⟩ ⟨.reference⟩).mulVec x.components) := by
  have h : (exportRows c t).Agrees c .perifocal .vector position := ⟨rfl, rfl, rfl, rfl⟩
  rw [readInReference, FrameRecord.read, ite_eq_left h, Option.map_some]
  simp only [exportRows, FrameRecord.write, List.map_map]
  rfl

/-- **Agreement on this change suffices.** It is also necessary, by reading one row. -/
theorem readInReference_eq_iff (reader : Configuration → FrameKernel OrbitFrame 3 ℝ)
    (c : Configuration) :
    (∀ t : Trajectory (⟨.perifocal⟩ : (kernelOf c).Frame),
      readInReference reader c (exportRows c t) = readInReference kernelOf c (exportRows c t)) ↔
    ∀ v, ((reader c).change ⟨.perifocal⟩ ⟨.reference⟩).mulVec v =
      (toReference c.elements).mulVec v := by
  simp only [readInReference_exportRows, Option.some.injEq]
  constructor
  · intro h v
    exact (List.cons.inj (h [⟨⟨v⟩⟩])).1
  · intro h t
    exact List.map_congr_left fun x _ => h x.components

/-- Count the node clockwise about the reference axis, keeping the other two turns. -/
noncomputable def clockwiseNode (c : Configuration) : Elements :=
  let t := c.elements.node
  { c.elements with node := ⟨t.cos, -t.sin, by rw [neg_mul_neg, t.unit]⟩ }

/-- **One record, opposite positions.** Both kernels are instances of `orbitKernel`, hence
grounded and orthonormal. Only the sense of the node differs. -/
theorem opposite_readings :
    let c := polarAtQuarterConfiguration
    let t : Trajectory (⟨.perifocal⟩ : (kernelOf c).Frame) := [inOrbitPlane c.elements 1 0]
    let r := exportRows c t
    readInReference kernelOf c r = some [![0, 1, 0]] ∧
      readInReference (fun a => orbitKernel (clockwiseNode a)) c r = some [![0, -1, 0]] := by
  intro c t r
  constructor
  · refine (readInReference_exportRows kernelOf c t).trans ?_
    change some [(toReference polarAtQuarterConfiguration.elements).mulVec ![1, 0, 0]] = _
    rw [configurations_elements.2, toReference_polarAtQuarter]
  · refine (readInReference_exportRows (fun a => orbitKernel (clockwiseNode a)) c t).trans ?_
    suffices (toReference (clockwiseNode polarAtQuarterConfiguration)).mulVec ![1, 0, 0]
        = ![0, -1, 0] from congrArg (fun v => some [v]) this
    rw [toReference_eq]
    funext i
    fin_cases i <;>
      simp [mulVec_eq_sum, FrameChange.thirdFirstThird, clockwiseNode, configurations_elements.2,
        polarAtQuarter, FrameChange.aboutThird, FrameChange.aboutFirst, quarter, none,
        FrameChange.comp, Fin.sum_univ_succ]

/-- State the sense of the node in the configuration. Both programs take `true` to mean
clockwise. -/
noncomputable def taggedKernel (p : Configuration × Bool) : FrameKernel OrbitFrame 3 ℝ :=
  if p.2 then orbitKernel (clockwiseNode p.1) else kernelOf p.1

/-- **One bit suffices for these two conventions.** A reader accepts exactly its own
sense of the node, even for an empty trajectory. -/
theorem read_tagged_iff (c : Configuration) (w r : Bool)
    (t : Trajectory (⟨.perifocal⟩ : (taggedKernel (c, w)).Frame)) :
    (FrameRecord.read taggedKernel (c, r) ⟨.perifocal⟩ .vector position
      (FrameRecord.write taggedKernel (c, w) t)).isSome ↔ w = r := by
  rw [FrameRecord.read_isSome_iff]
  simp [FrameRecord.Agrees, FrameRecord.write]

/-! ## (6) Provenance, with the frame in the node label

The provenance hypergraph is parametric in the type of its kind labels. Here a label is a
kind (a `KindOfProperty`) together with the `OrbitFrame` the node's components are read in; a
frame-free scalar says so, and nodes are named by a type of their own. The well-formedness
check then judges frames with the rule it already has for kinds: a plain wire must preserve
the label. -/

open PropertyKindCalculus.Provenance (EdgeFamily)

/-- The kind of the orbital elements: three angles that orient the orbit plane. -/
def orientation : KindOfProperty := { id := "orientation", scale := .ratio }

/-- A node of the pipeline: one value the computation holds. -/
inductive Node where
  /-- The orbital elements `Ω`, `i`, `ω`. -/
  | elements
  /-- The position, read in the perifocal frame. -/
  | position
  /-- The velocity, read in the perifocal frame. -/
  | velocity
  /-- The position, read in the reference frame. -/
  | referencePosition
  /-- The velocity, read in the reference frame. -/
  | referenceVelocity
  /-- The squared speed `v · v`. -/
  | speedSq
deriving DecidableEq, Repr

/-- How a node's value stands to the frames. -/
inductive Reading where
  /-- Components read in this frame. -/
  | inFrame (frame : OrbitFrame)
  /-- A scalar that names no frame. -/
  | frameFree
  /-- The data of a change of frame, from `source` to `target`. -/
  | change (source target : OrbitFrame)
deriving DecidableEq, Repr

/-- A node's label: its kind together with how it stands to the frames. -/
structure Label where
  /-- The kind of the node's value. -/
  kind : KindOfProperty
  /-- The frame its components are read in, if any. -/
  reading : Reading
deriving DecidableEq, Repr

/-- The label of the orbital elements. -/
def elementsLabel : Label := ⟨orientation, .change .perifocal .reference⟩

/-- The label of a reading of `kind` in `frame`. -/
def Label.inFrame (kind : KindOfProperty) (frame : OrbitFrame) : Label := ⟨kind, .inFrame frame⟩

/-- The pipeline: the elements and the perifocal state come in, the frame-change step
derives the reference state, and `v · v` leaves as a scalar that names no frame. -/
def pipeline : Provenance Node Label where
  ports := [
    ⟨.elements, elementsLabel, .config⟩,
    ⟨.position, .inFrame position .perifocal, .input⟩,
    ⟨.velocity, .inFrame velocity .perifocal, .input⟩,
    ⟨.referencePosition, .inFrame position .reference, .output⟩,
    ⟨.speedSq, ⟨specificEnergy, .frameFree⟩, .output⟩]
  intros := [⟨.referenceVelocity, .inFrame velocity .reference, .derived⟩]
  occurrences := [
    ⟨.step `toReference .none 2,
      [(.elements, elementsLabel), (.position, .inFrame position .perifocal)],
      .referencePosition, .inFrame position .reference, "pipeline", .anonymous⟩,
    ⟨.step `toReference .none 2,
      [(.elements, elementsLabel), (.velocity, .inFrame velocity .perifocal)],
      .referenceVelocity, .inFrame velocity .reference, "pipeline", .anonymous⟩,
    ⟨.product,
      [(.referenceVelocity, .inFrame velocity .reference),
       (.referenceVelocity, .inFrame velocity .reference)],
      .speedSq, ⟨specificEnergy, .frameFree⟩, "pipeline", .anonymous⟩]
  exits := [.referencePosition, .speedSq]

#guard pipeline.wellFormed

-- The reference position is derived from the elements and the perifocal position together.
#guard (pipeline.reachableFrom [.elements, .position]).contains .referencePosition
#guard !(pipeline.reachableFrom [.position]).contains .referencePosition

/-- The same pipeline with the frame change replaced by a plain wire: the perifocal
position passed on as the output position, which is declared to be read in `target`. -/
def wired (target : OrbitFrame) : Provenance Node Label :=
  { pipeline with
    ports := pipeline.ports.map fun p =>
      if p.node = .referencePosition then { p with kind := .inFrame position target } else p
    occurrences :=
      ⟨.copy, [(.position, .inFrame position .perifocal)],
        .referencePosition, .inFrame position target, "pipeline", .anonymous⟩
      :: pipeline.occurrences.drop 1 }

/-- The relabelling a subset export or a careless optimization performs: the perifocal
position passed on under a reference label. -/
def relabelled : Provenance Node Label := wired .reference

-- Refused: a wire may not change the label, and the frame is part of the label.
#guard !relabelled.wellFormed

-- Refused for that reason only: the wire is the one check that fails. Both ends carry their
-- declared labels and the same kind, `position`.
#guard !relabelled.occurrencesTyped
#guard relabelled.uniquelyDeclared && relabelled.resultsAreDerivations && relabelled.sourcesReach

-- The control: the same wire to an output declared in the perifocal frame is accepted, so
-- the frame is the only thing the refusal turns on.
#guard (wired .perifocal).wellFormed

end PropertyKindCalculus.DimensionExamples.OrbitFrames

end Blanket
