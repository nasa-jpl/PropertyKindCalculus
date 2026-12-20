/-
# Agreement of two frame readers (R20)

A reader may resolve a chain of frame changes in a different order, or use
different intermediate coordinates. What can we conclude from observations
at the two ends? Compare the baseline and vary one setting at a time. For a
fixed order these observations determine the action on every vector. For an
unknown order, one more reading suffices *if* it separates the intended
order from every other permutation.

This agreement test is derived. It imposes no convention on the frame data.
The factorization is a hypothesis on each implementation. A reader that
switches order depending on the input can evade the test.
-/

module

public import PropertyKindCalculus.Frame
import all PropertyKindCalculus.Frame

@[expose] public section Blanket

namespace PropertyKindCalculus.FrameChange

variable {I X R : Type} {n : Nat} {f g : Frame} [Zero R] [Add R] [Mul R]

/-- In written product order the rightmost stage acts first. Each stage
reads only its own setting. We require injectivity only at baseline.
The indices name slots, so two slots may use the same axis. -/
def ByStages (c : (I → X) → FrameChange n R f g) (b : I → X) (order : List I) : Prop :=
  order.Nodup ∧ ∃ step : I → X → (Fin n → R) → (Fin n → R),
    (∀ i ∈ order, Function.Injective (step i (b i))) ∧
    ∀ x v, (c x).mulVec v = order.foldr (fun i => step i (x i)) v

variable [DecidableEq I]

/-- Predict the action in a proposed order using only the baseline and
single-setting observations. Undo the baseline between successive readings. -/
def predict (c : (I → X) → FrameChange n R f g) (b : I → X)
    (undo : FrameChange n R g f) (order : List I) (x : I → X) (v : Fin n → R) :=
  order.foldr (fun i w => (c (fun j => if j = i then x i else b j)).mulVec (undo.mulVec w))
    ((c b).mulVec v)

/-- Single-setting observations determine the action of a fixed chain.
The unchanged prefix cancels by injectivity when peeling off the leftmost stage. -/
theorem ByStages.predict_eq {c : (I → X) → FrameChange n R f g} {b : I → X}
    {order : List I} (h : ByStages c b order) (undo : FrameChange n R g f)
    (right : ∀ v, (c b).mulVec (undo.mulVec v) = v) (x : I → X) (v : Fin n → R) :
    predict c b undo order x v = (c x).mulVec v := by
  obtain ⟨nd, step, inj, acts⟩ := h
  unfold predict
  rw [acts x]
  -- Keep the baseline action p of the stages already peeled off.
  suffices ∀ (l : List I) (p : (Fin n → R) → (Fin n → R)), l.Nodup →
      (∀ i ∈ l, Function.Injective (step i (b i))) → Function.Injective p →
      (∀ w, (c b).mulVec w = p (l.foldr (fun i => step i (b i)) w)) →
      (∀ i ∈ l, ∀ w, (c (fun j => if j = i then x i else b j)).mulVec w =
        p (l.foldr (fun j => step j (if j = i then x i else b j)) w)) →
      predict c b undo l x v = p (l.foldr (fun i => step i (x i)) v) from
    this order (fun w => w) nd inj (fun _ _ e => e) (acts b) (fun _ _ => acts _)
  intro l
  induction l with
  | nil => intro p _ _ _ base _; exact base v
  | cons i l ih =>
    intro p nd hi hp base single
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have cancel : Function.Injective (p ∘ step i (b i)) :=
      hp.comp (hi i (by simp))
    have rest := ih (p ∘ step i (b i)) tail (fun j hj => hi j (by simp [hj])) cancel base
      (fun j hj w => by
        have ne : i ≠ j := fun e => fresh (e.symm ▸ hj)
        simpa only [List.foldr_cons, ite_eq_right ne, Function.comp_apply] using single j (by simp [hj]) w)
    -- Changing i leaves every later setting at baseline in this observation.
    have skip (l : List I) (fresh : i ∉ l) (w : Fin n → R) :
        l.foldr (fun j => step j (if j = i then x i else b j)) w =
        l.foldr (fun j => step j (b j)) w := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        simp only [List.mem_cons, not_or] at fresh
        simp [Ne.symm fresh.1, ih fresh.2]
    change (c _).mulVec (undo.mulVec (predict c b undo l x v)) = _
    rw [rest, single i (by simp), List.foldr_cons, ite_eq_left rfl, skip l fresh, List.foldr_cons]
    apply congrArg p
    apply congrArg (step i (x i))
    apply cancel
    exact (base _).symm.trans (right _)

/-- If a reading separates the intended order from every alternative,
agreement there, at baseline and on each single setting implies agreement
on *all* settings and all vectors. The readers need not share stages. -/
theorem agree_of_probe {a c : (I → X) → FrameChange n R f g} {b : I → X}
    {p q : List I} (ha : ByStages a b p) (hc : ByStages c b q) (perm : p.Perm q)
    (undo : FrameChange n R g f) (right : ∀ v, (a b).mulVec (undo.mulVec v) = v)
    (base : (c b).mulVec = (a b).mulVec)
    (single : ∀ i u, (c (fun j => if j = i then u else b j)).mulVec =
      (a (fun j => if j = i then u else b j)).mulVec)
    {Y : Type} (read : ((Fin n → R) → Fin n → R) → Y) (w : I → X)
    (sep : ∀ r, p.Perm r → read (predict a b undo r w) = read (a w).mulVec → r = p)
    (pass : read (c w).mulVec = read (a w).mulVec) :
    q = p ∧ ∀ (x : I → X) {k : KindOfProperty} (z : InFrame f .vector k (Fin n → R)),
      InFrame.toFrameVector (c x) z = InFrame.toFrameVector (a x) z := by
  have cr : ∀ v, (c b).mulVec (undo.mulVec v) = v := by rw [base]; exact right
  have forced (x : I → X) : (c x).mulVec = predict a b undo q x := by
    funext v
    rw [← hc.predict_eq undo cr x v]
    simp only [predict, base, single]
  have e := sep q perm (by rw [← forced w]; exact pass)
  refine ⟨e, ?_⟩
  intro x k z
  have eq : (c x).mulVec = (a x).mulVec := by
    rw [forced x, e]
    exact funext (ha.predict_eq undo right x)
  simp only [InFrame.toFrameVector, eq]

end PropertyKindCalculus.FrameChange

end Blanket
