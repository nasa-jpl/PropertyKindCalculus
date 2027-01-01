/-
# Deriving frame checks from a 3–1–3 model

Use the coordinate matrices in NAIF eul2m_c, Particulars, with quarter
turns +Z, +X, −Z. The input is +X. A test chooses the active slots and
one output component. Which tests force the written order?
https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/eul2m_c.html
-/

module

public import PropertyKindCalculus
import all PropertyKindCalculus.Frame

@[expose] public section Blanket

namespace PropertyKindCalculus.Tests.Conformance

open PropertyKindCalculus.Conformance

abbrev Slot := Fin 3
abbrev Probe := List Slot × Fin 3

def turns (i : Slot) (v : Fin 3 → Int) : Fin 3 → Int :=
  match i with
  | 0 => fun j => match j with | 0 => v 1 | 1 => -v 0 | 2 => v 2
  | 1 => fun j => match j with | 0 => v 0 | 1 => v 2 | 2 => -v 1
  | 2 => fun j => match j with | 0 => -v 1 | 1 => v 0 | 2 => v 2

def change (order active : List Slot) : FrameChange 3 Int ⟨"a"⟩ ⟨"b"⟩ :=
  ⟨fun i j => (order.filter (· ∈ active)).foldr turns (fun k => if k = j then 1 else 0) i⟩

def read (order : List Slot) (test : Probe) : Int :=
  let x : InFrame ⟨"a"⟩ .vector { id := "length", scale := .ratio } (Fin 3 → Int) :=
    ⟨⟨fun i => if i = 0 then 1 else 0⟩⟩
  ((InFrame.toFrameVector (change order test.1) x).component test.2).components

def intended : List Slot := [0, 1, 2]

def orders : List (List Slot) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

theorem covered {q : List Slot} (perm : intended.Perm q) : q ∈ orders := by
  have all : ∀ i j k : Slot, [i, j, k].Nodup → [i, j, k] ∈ orders := by decide +kernel
  have len : q.length = 3 := perm.length_eq.symm
  match q with
  | [i, j, k] => exact all i j k (perm.nodup (by decide))
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at len

/-- All subsets of the three slots, with each output component observable. -/
def probes : List Probe :=
  let settings := intended.foldr (fun i xs => xs ++ xs.map (i :: ·)) [[]]
  settings.flatMap fun s => [0, 1, 2].map fun j => (s, j)

-- With all three slots available, one reading is enough.
theorem chosen : plan read id intended orders probes = some [(intended, 2)] := by
  decide +kernel

theorem sufficient {q : List Slot} (perm : intended.Perm q)
    (pass : read q (intended, 2) = -1) : q = intended := by
  apply (plan_some chosen).2.1 q (covered perm)
  intro t m
  obtain rfl := List.mem_singleton.mp m
  exact pass

-- If only two slots can be active, the generator chooses two Y readings.
def pairs := probes.filter fun t => t.1.length ≤ 2

theorem two : plan read id intended orders pairs = some [([1, 2], 1), ([0, 1], 1)] := by
  decide +kernel

example (ts : List Probe) (allowed : ts ⊆ pairs)
    (ok : Sufficient read id intended orders ts) : 2 ≤ ts.length :=
  (plan_some two).2.2 ts allowed ok

-- Single turns never determine the order. Failure differs from an empty plan.
example : plan read id intended orders (probes.filter fun t => t.1.length ≤ 1) = none := by
  decide +kernel

example : plan read id intended [intended] probes = some [] := by decide +kernel

-- If the only question is whether +X stays on the X axis with all turns
-- active, its X component suffices even though it cannot identify the order.
def staysOnX (q : List Slot) := decide ((read q (intended, 0)).natAbs = 1)

example : plan read staysOnX intended orders [(intended, 0)] = some [(intended, 0)] := by
  decide +kernel

example : plan read id intended orders [(intended, 0)] = none := by decide +kernel

-- A tempting first choice covers four of six rivals, but then needs two
-- more tests. The shortest suite starts with the second choice instead.
example : synthesize (fun h t => decide (h ∈ t))
    [[0, 1, 2, 3], [0, 1, 4], [2, 3, 5]] [0, 1, 2, 3, 4, 5] =
    some [[0, 1, 4], [2, 3, 5]] := by decide +kernel

/-- info: 'PropertyKindCalculus.Conformance.search_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms search_iff

/-- info: 'PropertyKindCalculus.Conformance.plan_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plan_some

/-- info: 'PropertyKindCalculus.Conformance.plan_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plan_none

/-- info: 'PropertyKindCalculus.Tests.Conformance.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sufficient

end PropertyKindCalculus.Tests.Conformance

end Blanket
