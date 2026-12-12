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

  1. **The frame is part of the type of a reading**, so it cannot be taken from a row.
     Selecting a subset of a trajectory keeps the frame, whichever rows are dropped, the
     first one and all of them included (`subset_keeps_frame`). Adding a perifocal reading
     to a reference reading does not elaborate.
  2. **The three rotations are orthonormal and so is their composite**
     (`toReference_isOrthonormal`). The hypothesis of every invariance result is
     discharged from `cos² + sin² = 1`, not assumed.
  3. **Fusing the rotations is licensed**: the single matrix an optimizer would build gives
     the reading the three staged rotations give (`fused_eq_staged`), and its transpose
     brings the reading back, in either order (`there_and_back`, `back_and_there`).
  4. **What the model asserts does not move**: the squared radius and the squared speed are
     the same number in both frames (`radiusSq_invariant`, `speedSq_invariant`). **A
     component moves** (`height_moves`): on a polar orbit the body a quarter turn past
     periapsis has no third component in the orbit plane's frame and a third component of
     `1` in the reference frame.
  5. **Sharding is licensed for a linear reduction, in one frame**: the resultant of a list
     of velocity increments, cut anywhere, reduced per shard and then changed of frame, is
     the resultant of the increments changed of frame one by one
     (`resultant_append`, `toFrameVector_resultant`). Shards read in different frames do not
     concatenate: the list is not well typed.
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
  * A frame here is an identity and a change of frame is a linear change of basis with a
    shared origin (the primary focus). A frame that rotates with time, an origin that moves,
    and curvilinear coordinates are outside `Frame`.
  * The frame is an index of the type and is erased at run time. A file written from a
    reading has to write the frame from the type, as `exportRows` does; reading the file
    back is an ingest, a boundary where the frame is declared again.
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

/-! ## Four frames and three kinds -/

/-- The orbit plane's own frame: first axis from the primary focus to periapsis, third axis
along the orbit normal. -/
def perifocal : Frame := { id := "perifocal" }

/-- First axis along the line of nodes, third axis along the orbit normal. -/
def nodeInOrbitPlane : Frame := { id := "ascending node, orbit plane" }

/-- First axis along the line of nodes, third axis along the reference `Z`. -/
def nodeInReferencePlane : Frame := { id := "ascending node, reference plane" }

/-- The frame of the reference plane: the axes `X`, `Y`, `Z` of the figure. -/
def reference : Frame := { id := "reference" }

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
noncomputable def aboutThird (f g : Frame) (t : Turn) : FrameChange 3 ℝ f g :=
  FrameChange.aboutThird f g t.cos t.sin

/-- A turn about the first axis. -/
noncomputable def aboutFirst (f g : Frame) (t : Turn) : FrameChange 3 ℝ f g :=
  FrameChange.aboutFirst f g t.cos t.sin

theorem aboutThird_isOrthonormal (f g : Frame) (t : Turn) :
    (aboutThird f g t).IsOrthonormal :=
  FrameLaws.aboutThird_isOrthonormal f g t.unit

theorem aboutFirst_isOrthonormal (f g : Frame) (t : Turn) :
    (aboutFirst f g t).IsOrthonormal :=
  FrameLaws.aboutFirst_isOrthonormal f g t.unit

/-- By `ω` about the orbit normal: periapsis to the line of nodes. -/
noncomputable def byPeriapsis (e : Elements) : FrameChange 3 ℝ perifocal nodeInOrbitPlane :=
  aboutThird _ _ e.periapsis

/-- By `i` about the line of nodes: the orbit plane onto the reference plane. -/
noncomputable def byInclination (e : Elements) :
    FrameChange 3 ℝ nodeInOrbitPlane nodeInReferencePlane :=
  aboutFirst _ _ e.inclination

/-- By `Ω` about `Z`: the line of nodes to the reference `X`. -/
noncomputable def byNode (e : Elements) : FrameChange 3 ℝ nodeInReferencePlane reference :=
  aboutThird _ _ e.node

/-- **The fused change of frame**: one matrix from the perifocal frame to the reference
frame. The frames in the types fix the order; no other pairing of the three composes. -/
noncomputable def toReference (e : Elements) : FrameChange 3 ℝ perifocal reference :=
  (byNode e).comp ((byInclination e).comp (byPeriapsis e))

/-- **The fused change is the library's three-turn matrix** through the same two intermediate
frames, the one the blueprint's figure of this example is drawn with at `Float`. -/
theorem toReference_eq (e : Elements) :
    toReference e = FrameChange.thirdFirstThird perifocal nodeInOrbitPlane nodeInReferencePlane reference
      e.node.cos e.node.sin e.inclination.cos e.inclination.sin
      e.periapsis.cos e.periapsis.sin := rfl

/-! ## (2) The composite is orthonormal -/

theorem toReference_isOrthonormal (e : Elements) : (toReference e).IsOrthonormal :=
  (aboutThird_isOrthonormal _ _ _).comp
    ((aboutFirst_isOrthonormal _ _ _).comp (aboutThird_isOrthonormal _ _ _))

/-! ## (3) Fusing the rotations is licensed, and the change can be undone -/

/-- **One matrix or three rotations: the same reading.** -/
theorem fused_eq_staged {k : KindOfProperty} (e : Elements)
    (x : InFrame perifocal .vector k (Fin 3 → ℝ)) :
    InFrame.toFrameVector (toReference e) x
      = InFrame.toFrameVector (byNode e)
          (InFrame.toFrameVector (byInclination e)
            (InFrame.toFrameVector (byPeriapsis e) x)) := by
  rw [toReference, toFrameVector_comp, toFrameVector_comp]

/-- **There and back.** The transpose of the fused matrix returns the perifocal reading. -/
theorem there_and_back {k : KindOfProperty} (e : Elements)
    (x : InFrame perifocal .vector k (Fin 3 → ℝ)) :
    InFrame.toFrameVector (toReference e).transpose (InFrame.toFrameVector (toReference e) x)
      = x :=
  toFrameVector_transpose (toReference_isOrthonormal e) x

/-- **Back and there.** The other order: a reference reading taken to the perifocal frame by
the transpose and returned by the fused matrix is the reading it was. -/
theorem back_and_there {k : KindOfProperty} (e : Elements)
    (y : InFrame reference .vector k (Fin 3 → ℝ)) :
    InFrame.toFrameVector (toReference e) (InFrame.toFrameVector (toReference e).transpose y)
      = y :=
  toFrameVector_of_transpose (toReference_isOrthonormal e) y

/-! ## (4) What does not move, and what does -/

/-- **The squared radius is the same number in both frames.** -/
theorem radiusSq_invariant (e : Elements) (r : InFrame perifocal .vector position (Fin 3 → ℝ)) :
    (InFrame.normSq hRadiusSq (InFrame.toFrameVector (toReference e) r)).components
      = (InFrame.normSq hRadiusSq r).components :=
  normSq_toFrameVector (toReference_isOrthonormal e) hRadiusSq r

/-- **The squared speed is the same number in both frames.** -/
theorem speedSq_invariant (e : Elements) (v : InFrame perifocal .vector velocity (Fin 3 → ℝ)) :
    (InFrame.normSq hSpeedSq (InFrame.toFrameVector (toReference e) v)).components
      = (InFrame.normSq hSpeedSq v).components :=
  normSq_toFrameVector (toReference_isOrthonormal e) hSpeedSq v

/-- A quarter turn. -/
noncomputable def quarter : Turn := ⟨0, 1, by norm_num⟩

/-- No turn. -/
noncomputable def none : Turn := ⟨1, 0, by norm_num⟩

/-- A polar orbit with its node on `X` and its periapsis on the node. -/
noncomputable def polar : Elements := ⟨none, quarter, none⟩

/-- A position in the orbit plane, read in the perifocal frame: the third component is
zero for every point of the orbit. -/
noncomputable def inOrbitPlane (x y : ℝ) : InFrame perifocal .vector position (Fin 3 → ℝ) :=
  ⟨⟨![x, y, 0]⟩⟩

/-- **A component moves.** On the polar orbit, the body a quarter turn past periapsis has
third component `0` in the perifocal frame and `1` in the reference frame. One position,
two frames. -/
theorem height_moves :
    (InFrame.toFrameVector (toReference polar) (inOrbitPlane 0 1)).components 2
      ≠ (inOrbitPlane 0 1).components 2 := by
  have hl : (InFrame.toFrameVector (toReference polar) (inOrbitPlane 0 1)).components 2
      = (1 : ℝ) := by
    rw [InFrame.toFrameVector_components, mulVec_eq_sum]
    simp [toReference, byNode, byInclination, byPeriapsis, aboutThird, aboutFirst, polar,
      FrameChange.aboutThird, FrameChange.aboutFirst,
      quarter, none, inOrbitPlane, FrameChange.comp, Fin.sum_univ_succ,
      InFrame.components]
  rw [hl]
  simp [inOrbitPlane, InFrame.components]

/-! ## (1) The frame is in the type — a subset cannot change it -/

/-- A trajectory: positions all read in the one frame `f`. -/
abbrev Trajectory (f : Frame) := List (InFrame f .vector position (Fin 3 → ℝ))

/-- What goes to a file: one frame for the whole file, and the rows of numbers. -/
structure Export where
  /-- The frame the rows are stated in. -/
  frame : Frame
  /-- The rows. -/
  rows : List (Fin 3 → ℝ)

/-- **Write a trajectory.** The file's frame is the trajectory's type index. No row is
consulted for it. -/
def exportRows {f : Frame} (t : Trajectory f) : Export := ⟨f, t.map (·.components)⟩

/-- **A subset of the rows is stated in the frame of the whole**, whichever rows the
selection keeps. -/
theorem subset_keeps_frame {f : Frame} (keep : InFrame f .vector position (Fin 3 → ℝ) → Bool)
    (t : Trajectory f) : (exportRows (t.filter keep)).frame = (exportRows t).frame := rfl

/-- The empty selection too: there is no first row to take a frame from, and the file
still says `reference`. -/
example : (exportRows ([] : Trajectory reference)).frame = reference := rfl

/-- **Readings in two frames do not add.** The sum is not a wrong number; it is not an
expression. -/
example : True := by
  fail_if_success
    (have := fun (rP : InFrame perifocal .vector position (Fin 3 → ℝ))
        (rR : InFrame reference .vector position (Fin 3 → ℝ)) => InFrame.add hPosition rP rR)
  trivial

/-- With the change of frame applied, they do. -/
noncomputable example (e : Elements) (rP : InFrame perifocal .vector position (Fin 3 → ℝ))
    (rR : InFrame reference .vector position (Fin 3 → ℝ)) :
    InFrame reference .vector position (Fin 3 → ℝ) :=
  InFrame.add hPosition (InFrame.toFrameVector (toReference e) rP) rR

/-! ## (5) Sharding a linear reduction

A list of velocity increments, each read in the perifocal frame. Their resultant is a sum,
so it may be cut into shards and each shard reduced on its own worker. -/

/-- The resultant of a first reading and the readings after it, all in one frame. -/
noncomputable def resultant {f : Frame} {k : KindOfProperty} (hk : DifferenceKind k)
    (x : InFrame f .vector k (Fin 3 → ℝ)) (xs : List (InFrame f .vector k (Fin 3 → ℝ))) :
    InFrame f .vector k (Fin 3 → ℝ) :=
  xs.foldl (fun a b => InFrame.add hk a b) x

/-- **Cut anywhere.** The resultant over two shards is the second shard reduced onto the
resultant of the first. -/
theorem resultant_append {f : Frame} {k : KindOfProperty} (hk : DifferenceKind k)
    (x : InFrame f .vector k (Fin 3 → ℝ)) (xs ys : List (InFrame f .vector k (Fin 3 → ℝ))) :
    resultant hk x (xs ++ ys) = resultant hk (resultant hk x xs) ys := by
  rw [resultant, List.foldl_append]; rfl

/-- **Reduce then change frame, or change frame then reduce.** The change of frame is
linear, so it commutes with the reduction: a worker may reduce its shard in the perifocal
frame and hand over one reading. -/
theorem toFrameVector_resultant {f g : Frame} {k : KindOfProperty} (hk : DifferenceKind k)
    (c : FrameChange 3 ℝ f g) (x : InFrame f .vector k (Fin 3 → ℝ))
    (xs : List (InFrame f .vector k (Fin 3 → ℝ))) :
    InFrame.toFrameVector c (resultant hk x xs)
      = resultant hk (InFrame.toFrameVector c x) (xs.map (InFrame.toFrameVector c)) := by
  induction xs generalizing x with
  | nil => simp only [resultant, List.foldl_nil, List.map_nil]
  | cons y ys ih =>
      simp only [resultant, List.foldl_cons, List.map_cons] at ih ⊢
      rw [← toFrameVector_add]
      exact ih _

/-- **Shards read in different frames do not concatenate.** -/
example : True := by
  fail_if_success
    (have := fun (a : List (InFrame perifocal .vector velocity (Fin 3 → ℝ)))
        (b : List (InFrame reference .vector velocity (Fin 3 → ℝ))) => a ++ b)
  trivial

/-! ## (6) Provenance, with the frame in the node label

The provenance hypergraph is parametric in the type of its kind labels. Here a label is a
kind (a `KindOfProperty`) together with the `Frame` the node's components are read in; a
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
  | inFrame (frame : Frame)
  /-- A scalar that names no frame. -/
  | frameFree
  /-- The data of a change of frame, from `source` to `target`. -/
  | change (source target : Frame)
deriving DecidableEq, Repr

/-- A node's label: its kind together with how it stands to the frames. -/
structure Label where
  /-- The kind of the node's value. -/
  kind : KindOfProperty
  /-- The frame its components are read in, if any. -/
  reading : Reading
deriving DecidableEq, Repr

/-- The label of the orbital elements. -/
def elementsLabel : Label := ⟨orientation, .change perifocal reference⟩

/-- The label of a reading of `kind` in `frame`. -/
def Label.inFrame (kind : KindOfProperty) (frame : Frame) : Label := ⟨kind, .inFrame frame⟩

/-- The pipeline: the elements and the perifocal state come in, the frame-change step
derives the reference state, and `v · v` leaves as a scalar that names no frame. -/
def pipeline : Provenance Node Label where
  ports := [
    ⟨.elements, elementsLabel, .config⟩,
    ⟨.position, .inFrame position perifocal, .input⟩,
    ⟨.velocity, .inFrame velocity perifocal, .input⟩,
    ⟨.referencePosition, .inFrame position reference, .output⟩,
    ⟨.speedSq, ⟨specificEnergy, .frameFree⟩, .output⟩]
  intros := [⟨.referenceVelocity, .inFrame velocity reference, .derived⟩]
  occurrences := [
    ⟨.step `toReference .none 2,
      [(.elements, elementsLabel), (.position, .inFrame position perifocal)],
      .referencePosition, .inFrame position reference, "pipeline", .anonymous⟩,
    ⟨.step `toReference .none 2,
      [(.elements, elementsLabel), (.velocity, .inFrame velocity perifocal)],
      .referenceVelocity, .inFrame velocity reference, "pipeline", .anonymous⟩,
    ⟨.product,
      [(.referenceVelocity, .inFrame velocity reference),
       (.referenceVelocity, .inFrame velocity reference)],
      .speedSq, ⟨specificEnergy, .frameFree⟩, "pipeline", .anonymous⟩]
  exits := [.referencePosition, .speedSq]

#guard pipeline.wellFormed

-- The reference position is derived from the elements and the perifocal position together.
#guard (pipeline.reachableFrom [.elements, .position]).contains .referencePosition
#guard !(pipeline.reachableFrom [.position]).contains .referencePosition

/-- The same pipeline with the frame change replaced by a plain wire: the perifocal
position passed on as the output position, which is declared to be read in `target`. -/
def wired (target : Frame) : Provenance Node Label :=
  { pipeline with
    ports := pipeline.ports.map fun p =>
      if p.node = .referencePosition then { p with kind := .inFrame position target } else p
    occurrences :=
      ⟨.copy, [(.position, .inFrame position perifocal)],
        .referencePosition, .inFrame position target, "pipeline", .anonymous⟩
      :: pipeline.occurrences.drop 1 }

/-- The relabelling a subset export or a careless optimization performs: the perifocal
position passed on under a reference label. -/
def relabelled : Provenance Node Label := wired reference

-- Refused: a wire may not change the label, and the frame is part of the label.
#guard !relabelled.wellFormed

-- Refused for that reason only: the wire is the one check that fails. Both ends carry their
-- declared labels and the same kind, `position`.
#guard !relabelled.occurrencesTyped
#guard relabelled.uniquelyDeclared && relabelled.resultsAreDerivations && relabelled.sourcesReach

-- The control: the same wire to an output declared in the perifocal frame is accepted, so
-- the frame is the only thing the refusal turns on.
#guard (wired perifocal).wellFormed

end PropertyKindCalculus.DimensionExamples.OrbitFrames

end Blanket
