/-
`examples.tape_end_to_end_chain` — **the chain, composed**: from the tape a `[NumCarrier α]` kernel
records, through the compaction pass, to the program every backend prints. With table fetches,
`pipeline_denotes_tables` requires the interpreter and generator to resolve the same tables.

The pieces existed separately: `evalTape` re-evaluates the recorded tape at any inputs
(`paradigm.tape_eval`); `cseCompact_denotation_of_named` (`examples.tape_cse_denotation`) says the
compacted tape has the same value at every original node, read through the remap; `SL.genSL_denotes`
(`paradigm.tape_straight_line`) says the program `genSL` reads off a tape runs as the tape. Composed:
for every well-formed tape — const leaves included, the AVS recording among them — the emitted program
of its CSE'd form, run at any environment, holds at the remapped slot of every original node exactly
the value the original tape computes there (`pipeline_denotes`). Neither the compacted tape's
evaluation nor a leaf condition is assumed: the program's existence supplies the former
(`genSL_denotes_noTables`), `cseCompact_denotation_unconditional` the latter.

The computational companion (`#guard chainHolds`) runs the chain from the *raw* AVS recording
(`recordRaw`, before any compaction): `checkWF` accepts it, `genSL` succeeds on its CSE'd form, and
`SL.run` of the program agrees bit for bit with `evalTape` of the raw tape at the remapped slot of
*every* original node — the theorem's conclusion, exercised through the remap. Builds under the
`Examples` glob; axioms pinned.
-/

module

public import PropertyKindCalculus.Examples.TapeCseDenotation
public import PropertyKindCalculus.Torch.Paradigm.TapeStraightLine
public import PropertyKindCalculus.Torch.Paradigm.TapeCodegen
meta import PropertyKindCalculus.Examples.TapeCseDenotation
meta import PropertyKindCalculus.Torch.Paradigm.TapeStraightLine
meta import PropertyKindCalculus.Torch.Paradigm.TapeCodegen

@[expose] public section Blanket

open PropertyKindCalculus.Paradigm (TapeM CpuTape CpuNode LutTable)
open PropertyKindCalculus.Examples.TapeCseStructural (cseCompact_wellFormed)
open PropertyKindCalculus.Paradigm.TapeCSE (cseCompact)
open PropertyKindCalculus.Paradigm.TapeCodegen
open PropertyKindCalculus.Paradigm.TapeCodegen.SL (genSL run genSL_denotes_noTables)
open PropertyKindCalculus.Examples.TapeCseDenotation (cseCompact_denotation_unconditional cseCompact_leaf_scalar)
open PropertyKindCalculus.Examples.TapeCodegenEndToEnd (recordRaw)

namespace PropertyKindCalculus.Examples.TapeEndToEndChain

/-- A proposed value vector agrees on a parent-closed set of remapped slots exactly when it satisfies
the original nodes' equations under the resolved tables. No run of the raw tape is needed. -/
theorem pipeline_cone_iff (t : CpuTape Float) (hwf : WF t)
    {tbls : Array LutTable} {tables : String → Option LutTable} (ht : SL.TablesAgree tbls tables)
    {prog : SL.SLProg} (hg : SL.genSL (cseCompact t).1 tbls = .ok prog)
    (env : String → Float) (vals : Array Float) (keep : Nat → Prop)
    (closed : ∀ i n, t.getNode? i = some n → keep i → ∀ p ∈ n.parents, keep p) :
    (∀ i, i < t.size → keep i →
      (SL.run env prog).getD ((cseCompact t).2.getD i i) 0.0 = vals.getD i 0.0) ↔
    ∀ i n, t.getNode? i = some n → keep i →
      SL.stepValT tables env vals n = .ok (vals.getD i 0.0) := by
  have hrun := (SL.evalTapeT_node_value tables env _ (cseCompact_wellFormed t hwf) _
    (SL.genSL_denotes ht env hg)).2
  let val := fun i => (SL.run env prog).getD ((cseCompact t).2.getD i i) 0.0
  have localStep (i : Nat) (n : CpuNode Float) (hn : t.getNode? i = some n)
      (hp : ∀ p ∈ n.parents, val p = vals.getD p 0.0) :
      SL.stepValT tables env vals n = .ok (val i) := by
    obtain ⟨m, hm, hname, hpar, hscalar⟩ := cseCompact_leaf_scalar t hwf i n hn
    have hargs : m.parents.map (fun p => (SL.run env prog).getD p 0.0) =
        n.parents.map (fun p => vals.getD p 0.0) := by
      rw [hpar, Array.map_map]
      exact Array.map_congr_left hp
    have he : m.parents.isEmpty = n.parents.isEmpty := by simp [Array.isEmpty, hpar]
    have h := hrun _ m hm
    unfold SL.stepValT at h ⊢
    rw [hargs, he, hname, hscalar] at h
    exact h
  constructor
  · intro agree i n hn hk
    have hi : i < t.size := (Array.getElem?_eq_some_iff.mp hn).1
    exact (localStep i n hn fun p hp =>
      agree p (Nat.lt_trans (hwf i n hn p hp) hi) (closed i n hn hk p hp)).trans
      (congrArg Except.ok (agree i hi hk))
  · intro eqn i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi hk
      have hn : t.getNode? i = some (t.nodes[i]'hi) := Array.getElem?_eq_getElem hi
      exact Except.ok.inj ((localStep i _ hn fun p hp =>
        ih p (hwf i _ hn p hp) (Nat.lt_trans (hwf i _ hn p hp) hi)
          (closed i _ hn hk p hp)).symm.trans (eqn i _ hn hk))

/-- Specialize the cone to the whole tape. -/
theorem pipeline_slots_iff (t : CpuTape Float) (hwf : WF t)
    {tbls : Array LutTable} {tables : String → Option LutTable} (ht : SL.TablesAgree tbls tables)
    {prog : SL.SLProg} (hg : SL.genSL (cseCompact t).1 tbls = .ok prog)
    (env : String → Float) (vals : Array Float) :
    (∀ i, i < t.size →
      (SL.run env prog).getD ((cseCompact t).2.getD i i) 0.0 = vals.getD i 0.0) ↔
    ∀ i n, t.getNode? i = some n →
      SL.stepValT tables env vals n = .ok (vals.getD i 0.0) := by
  simpa using
    pipeline_cone_iff t hwf ht hg env vals (fun _ => True) (by intros; trivial)

/-- With the same lookup semantics, compaction and generation preserve every raw slot. -/
theorem pipeline_denotes_tables (t : CpuTape Float) (hwf : WF t)
    {tbls : Array LutTable} {tables : String → Option LutTable} (ht : SL.TablesAgree tbls tables)
    {prog : SL.SLProg} (hg : SL.genSL (cseCompact t).1 tbls = .ok prog)
    (env : String → Float) (vals : Array Float) (hv : evalTapeT tables env t = .ok vals) :
    ∀ i, i < t.size →
      (SL.run env prog).getD ((cseCompact t).2.getD i i) 0.0 = vals.getD i 0.0 :=
  (pipeline_slots_iff t hwf ht hg env vals).2 (SL.evalTapeT_node_value tables env t hwf vals hv).2

/-- **The chain.** For any well-formed tape, if `genSL` produces a program for the CSE'd tape, then at
every environment the program's run holds, at the remapped slot of every original node, the value
`evalTape` computes for that node on the original tape. No leaf condition: merged const leaves are
covered by `cseCompact_denotation_unconditional`. The source kernel's value at `Float` is `vals.getD id`
by the per-kernel faithfulness theorems (`examples.tape_codegen_end_to_end`), so this closes
source → tape → compacted tape → program. -/
theorem pipeline_denotes (t : CpuTape Float) (hwf : WF t)
    {prog : SL.SLProg} (hg : genSL (cseCompact t).1 #[] = .ok prog)
    (env : String → Float) (vals : Array Float) (hv : evalTape env t = .ok vals) :
    ∀ id, id < t.size →
      (run env prog).getD ((cseCompact t).2.getD id id) 0.0 = vals.getD id 0.0 :=
  cseCompact_denotation_unconditional t hwf env vals (run env prog) hv
    (genSL_denotes_noTables env hg)

/-- The chain, run from the raw AVS recording: `checkWF` accepts the raw tape, `genSL` succeeds on its
CSE'd form, and `SL.run` of that program agrees with `evalTape` of the raw tape bit for bit at the
remapped slot of every original node (the remap is exercised, not bypassed). -/
def chainHolds (env : String → Float) : Bool :=
  match recordRaw with
  | .error _ => false
  | .ok (t, _) =>
    let (t', remap) := cseCompact t
    match checkWF t, genSL t' #[], evalTape env t with
    | .ok (), .ok prog, .ok vals =>
        (List.range t.size).all fun id =>
          ((run env prog).getD (remap.getD id id) 0.0).toBits == (vals.getD id 0.0).toBits
    | _, _, _ => false

def demoEnv : String → Float := fun s =>
  if s = "a" then 0.3 else if s = "b" then 1.2 else if s = "c" then 0.8 else if s = "d" then 0.1
  else if s = "ndvi" then 0.55 else if s = "r" then 0.7 else 0.25

#guard chainHolds demoEnv

/-- info: 'PropertyKindCalculus.Examples.TapeEndToEndChain.pipeline_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pipeline_denotes

/-- info: 'PropertyKindCalculus.Examples.TapeEndToEndChain.pipeline_cone_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pipeline_cone_iff

/-- info: 'PropertyKindCalculus.Examples.TapeEndToEndChain.pipeline_slots_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pipeline_slots_iff

/-- info: 'PropertyKindCalculus.Examples.TapeEndToEndChain.pipeline_denotes_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pipeline_denotes_tables

end PropertyKindCalculus.Examples.TapeEndToEndChain

end Blanket
