module

public import naif.Selective
import all naif.Selective

@[expose] public section

namespace Stage

/- A certificate can be transported across a revision if the formula on file is
   unchanged and each input it reads agrees. Checking just the read set is unsound. -/
variable {I Text : Type}
def reusable (interpret : Text → Query) (before after : I → Text)
    (old new : Model) (i : I) :=
  before i = after i ∧ ∀ k, (interpret (before i)).reads k → old k = new k

theorem reuse_sound (interpret : Text → Query) (before after : I → Text)
    (old new : Model) (i : I) (h : reusable interpret before after old new i) :
    (interpret (before i)).eval old = (interpret (after i)).eval new := by
  rw [← h.1]
  exact transport _ _ _ h.2

theorem same_reads_wrong_result :
    ∃ p q : Query, (∀ k, p.reads k ↔ q.reads k) ∧
      ∃ a : Model, p.eval a ∧ ¬ q.eval a := by
  refine ⟨.atom "product" [0,1,2], .atom "product" [0,2,1], fun _ => Iff.rfl,
    fun _ xs => xs = [0,1,2], rfl, ?_⟩
  simp [Query.eval]

open Classical in
noncomputable def restoreText (before after : I → Text) (edit : I → Prop) :=
  fun i => if edit i then before i else after i

/-- Separate edits to formulas from edits to shared inputs. The two lower bounds
    are simultaneous and are attained together. They concern reuse of the previous
    proof, not the truth of a rewritten claim. -/
theorem joint_least (interpret : Text → Query) (before after : I → Text)
    (old new : Model) (target edit : I → Prop) (undo : String → Prop) :
    (∀ i, target i → reusable interpret before (restoreText before after edit)
      old (restore old new undo) i) ↔
    (∀ i, target i → before i ≠ after i → edit i) ∧
    (∀ k, need (fun i => interpret (before i)) target old new k → undo k) := by
  constructor
  · intro h
    refine ⟨?_, (least _ _ _ _ _).mp (fun i hi => (h i hi).2)⟩
    intro i hi ne
    apply Classical.byContradiction
    intro miss
    exact ne (by simpa [restoreText,miss] using (h i hi).1)
  · rintro ⟨hf,hk⟩ i hi
    refine ⟨?_,(least _ _ _ _ _).mpr hk i hi⟩
    by_cases he : edit i
    · simp [restoreText,he]
    · have e : before i = after i := Classical.byContradiction fun ne => he (hf i hi ne)
      simp [restoreText,he,e]
end Stage
