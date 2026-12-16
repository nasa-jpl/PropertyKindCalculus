/-
# Eager-tape provenance: the fderiv endpoint for tapes recorded with `Tape.apply`

`PRSimulation.lean` proves the fderiv endpoint for the *lowered* tape `GraphData.toTape`. This
module proves it for the tape a program actually records, one `Tape.apply` at a time.

* `TapeInv t ctx bp` is what the reverse-pass induction carries: the tape has one live node per
  context entry, stores `ctx`, sends contributions only to earlier nodes, and its dense reverse
  pass computes `bp`.
* `TapeInv.apply` is the step for one recorded operator with a single value output and no alias
  rule in effect. `TapeInv.unary` and `TapeInv.binary` instantiate it for `CpuTape.unary` and
  `CpuTape.binary`, with the VJP of the operator's `LawfulNode.ofArm` node.
* `EagerBuilds g x t` relates the recorded tape `t` to the graph `g` of `ofArm` nodes.
* `direct_PR_soundness_eager`: on such a tape the dense reverse pass succeeds and the `Γ`-prefix
  of its output realises `(fderiv ℝ evalVec x)† seed`. `forwardSim_eager` is the forward half.

Each recorded operator carries two hypotheses about its rule: no alias applies at its parents
(`min x x` and `max x x` record one parent, which is a different node), and the rule emits its
contributions in port order.

The eager tape is `Tape (Tape.Value ℝ)` (`VTape`): its values are tensors or data, and its dense
gradients are `liftPack` of a typed context. The lowered tape of `PRSimulation.lean` stays
`Tape (SomeTensor ℝ)`.
-/

module

public import PropertyKindCalculus.Uncertainty.Experiments.PRSimulation

@[expose] public noncomputable section Blanket

open TorchLean TorchLean.Tensor TorchLean.Tape PropertyKindCalculus.Paradigm
open TorchLean.TypedGraph.GraphM (ResolvedArgs)

namespace PRSim

/-- The eager CPU tape over `ℝ`, with its nodes and values. -/
abbrev VAny   := Tape.Value ℝ
abbrev VTape  := Tape (Tape.Value ℝ)
abbrev VNode  := Tape.Node (Tape.Value ℝ)

/-- A typed tensor as a value of the eager tape. -/
@[reducible] def mkVal {s : Shape} (t : Tensor ℝ s) : VAny := .tensor (mkAny t)

/-- A typed context as an array of eager-tape values. -/
def liftPack {ss : List Shape} (w : TensorPack ℝ ss) : Array VAny :=
  (TensorPack.erase w).map Tape.Value.tensor

@[simp] theorem size_liftPack {ss : List Shape} (w : TensorPack ℝ ss) :
    (liftPack w).size = ss.length := by simp [liftPack]

theorem liftPack_snoc {ss : List Shape} {τ : Shape} (w : TensorPack ℝ ss) (y : Tensor ℝ τ) :
    liftPack (Pack.snoc w y) = (liftPack w).push (mkVal y) := by
  simp [liftPack, mkVal, mkAny]

theorem liftPack_getElem? {ss : List Shape} (w : TensorPack ℝ ss) (i : Fin ss.length) :
    (liftPack w)[i.val]? = some (mkVal (Pack.get w i)) := by
  rw [liftPack, Array.getElem?_map, toAnyArray_getElem?]
  rfl

/-- `liftPack` is injective, so a result stated through it determines the context. -/
theorem liftPack_injective {ss : List Shape} {a b : TensorPack ℝ ss}
    (h : liftPack a = liftPack b) : TensorPack.erase a = TensorPack.erase b := by
  apply Array.ext'
  have := congrArg Array.toList h
  simp only [liftPack, Array.toList_map] at this
  exact List.map_injective_iff.mpr (fun _ _ h => Tape.Value.tensor.inj h) this

/-! ## The reverse pass of a tape extended by one node -/

section Push

variable {V : Type}

/-- Appending a node keeps the nodes at existing ids. -/
theorem getNode?_addNode_of_lt (t : Tape V) (nd : Tape.Node V) {id : Nat}
    (hid : id < t.nodes.size) : (t.addNode nd).1.getNode? id = t.getNode? id := by
  simp [Tape.getNode?, Tape.addNode, Array.getElem?_push_lt hid, Array.getElem?_eq_getElem hid]

variable [GradValue V]

/-- `addGradAll` without the bounds proof of its update. -/
theorem addGradAll_eq (t : Tape V) (grads : Array V) (id : Nat) (g : V) :
    Tape.addGradAll t grads id g =
      match t.getNode? id with
      | none => .error "autograd: invalid parent id during backward"
      | some node =>
        if node.requiresGrad = false then .ok grads
        else if h : GradValue.shape g = GradValue.shape node.value then
          (GradValue.check g node.value).bind fun _ =>
            match grads[id]? with
            | none => .error "autograd: internal error (gradient array out of bounds)"
            | some existing =>
              if hex : GradValue.shape existing = GradValue.shape node.value then
                (GradValue.add (GradValue.retag existing node.value hex)
                  (GradValue.retag g node.value h)).map fun s => grads.setIfInBounds id s
              else .error "autograd: gradient array has wrong shape for node"
        else .error "autograd: gradient contribution has wrong shape for parent" := by
  unfold Tape.addGradAll
  cases t.getNode? id with
  | none => rfl
  | some node =>
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    split
    · rfl
    · split
      · rename_i hshape
        cases GradValue.check g node.value with
        | error e => rfl
        | ok u =>
          dsimp only
          split
          · rename_i hget; simp [hget]
          · rename_i existing hget
            simp only [hget]
            split
            · rename_i hex
              generalize GradValue.add (GradValue.retag existing node.value hex)
                (GradValue.retag g node.value hshape) = r
              cases r with
              | error e => rfl
              | ok s =>
                have hid : id < grads.size := (Array.getElem?_eq_some_iff.mp hget).1
                simp [Except.map, Array.setIfInBounds, hid]
            · rfl
      · rfl

/-- A successful `addGradAll` keeps the size of the gradient array. -/
theorem addGradAll_size {t : Tape V} {grads grads' : Array V} {id : Nat} {g : V}
    (h : Tape.addGradAll t grads id g = .ok grads') : grads'.size = grads.size := by
  rw [addGradAll_eq] at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases hc : GradValue.check g _ with
        | error e => rw [hc] at h; cases h
        | ok u =>
          rw [hc] at h
          dsimp only [Except.bind] at h
          split at h
          · cases h
          · split at h
            · rename_i existing _ hex
              generalize GradValue.add (GradValue.retag existing _ hex) _ = r at h
              cases r with
              | error e => cases h
              | ok s => cases h; simp
            · cases h
      · cases h

/-- A successful fold of `addGradAll` keeps the size of the gradient array. -/
theorem foldlM_addGradAll_size (t : Tape V) :
    ∀ (cs : List (Nat × V)) {acc acc' : Array V},
      cs.foldlM (fun acc2 (pid, pg) => Tape.addGradAll (t := t) acc2 pid pg) acc = .ok acc' →
      acc'.size = acc.size
  | [], _, _, h => by cases h; rfl
  | (pid, pg) :: tl, acc, acc', h => by
      cases hret : Tape.addGradAll (t := t) acc pid pg with
      | error e => simp [List.foldlM, hret, Result.bind_error] at h
      | ok acc1 =>
        simp only [List.foldlM, hret, Result.bind_ok] at h
        exact (foldlM_addGradAll_size t tl h).trans (addGradAll_size hret)

/-- A successful reverse step keeps the size of the gradient array. -/
theorem backwardDenseFromStep_size {t : Tape V} {acc acc' : Array V} {id : Nat}
    (h : Tape.backwardDenseFromStep (t := t) acc id = .ok acc') : acc'.size = acc.size := by
  rw [Tape.backwardDenseFromStep_eq] at h
  cases hn : t.getNode? id with
  | none => rw [hn] at h; cases h
  | some node =>
    rw [hn] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h; rfl
    · cases hg : acc[id]? with
      | none => rw [hg] at h; cases h
      | some g =>
        rw [hg] at h
        dsimp only at h
        split at h
        · rename_i hshape
          cases hc : GradValue.check g node.value with
          | error e => rw [hc] at h; cases h
          | ok u =>
            rw [hc] at h
            dsimp only at h
            cases hb : node.contributions id (GradValue.retag g node.value hshape) with
            | error e => rw [hb] at h; cases h
            | ok cs =>
              rw [hb] at h
              dsimp only at h
              rw [← Array.foldlM_toList] at h
              exact foldlM_addGradAll_size t _ h
        · cases h

/-- `addGradAll` into the prefix range commutes with pushing an unused last slot. -/
theorem addGradAll_addNode_push (t : Tape V) (nd : Tape.Node V) (v : V) (acc : Array V)
    (hacc : acc.size = t.nodes.size) (pid : Nat) (pg : V) (hpid : pid < t.nodes.size) :
    Tape.addGradAll (t := (t.addNode nd).1) (acc.push v) pid pg =
      Except.map (fun a => a.push v) (Tape.addGradAll (t := t) acc pid pg) := by
  have hpidAcc : pid < acc.size := by simpa [hacc] using hpid
  have hnodePrev : Tape.getNode? (t := t) pid = some (t.nodes[pid]'hpid) := by
    simp [Tape.getNode?, Array.getElem?_eq_getElem hpid]
  have hnodeNext : Tape.getNode? (t := (t.addNode nd).1) pid = some (t.nodes[pid]'hpid) := by
    rw [getNode?_addNode_of_lt t nd hpid, hnodePrev]
  have hgetPrev : acc[pid]? = some (acc[pid]'hpidAcc) := Array.getElem?_eq_getElem hpidAcc
  have hgetNext : (acc.push v)[pid]? = some (acc[pid]'hpidAcc) := Array.getElem?_push_lt hpidAcc
  generalize t.nodes[pid]'hpid = nodeAt at hnodePrev hnodeNext
  rw [addGradAll_eq, addGradAll_eq]
  simp only [hnodePrev, hnodeNext, hgetPrev, hgetNext]
  by_cases hreq : nodeAt.requiresGrad = false
  · simp [hreq, Except.map]
  · simp only [ite_eq_right hreq]
    by_cases hshape : GradValue.shape pg = GradValue.shape nodeAt.value
    · simp only [dite_eq_left hshape]
      cases GradValue.check pg nodeAt.value with
      | error e => rfl
      | ok u =>
        dsimp only [Except.bind]
        by_cases hex : GradValue.shape acc[pid] = GradValue.shape nodeAt.value
        · simp only [dite_eq_left hex]
          generalize GradValue.add (GradValue.retag acc[pid] nodeAt.value hex)
              (GradValue.retag pg nodeAt.value hshape) = r
          cases r with
          | error e => rfl
          | ok s => simp [Except.map, Array.setIfInBounds, hpidAcc, Array.set_push,
              Nat.lt_succ_of_lt hpidAcc]
        · simp [hex, Except.map]
    · simp [hshape, Except.map]

/-- Folding `addGradAll` over contributions into the prefix range commutes with the push. -/
theorem foldlM_addGradAll_addNode_push (t : Tape V) (nd : Tape.Node V) (v : V) :
    ∀ (cs : List (Nat × V)) (acc : Array V), acc.size = t.nodes.size →
      (∀ {pid : Nat} {pg : V}, (pid, pg) ∈ cs → pid < t.nodes.size) →
      cs.foldlM (fun acc2 (pid, pg) => Tape.addGradAll (t := (t.addNode nd).1) acc2 pid pg)
          (acc.push v) =
        Except.map (fun a => a.push v)
          (cs.foldlM (fun acc2 (pid, pg) => Tape.addGradAll (t := t) acc2 pid pg) acc)
  | [], acc, _, _ => rfl
  | (pid, pg) :: tl, acc, hacc, hpids => by
      have hpid : pid < t.nodes.size := hpids (List.mem_cons_self ..)
      have hhead := addGradAll_addNode_push t nd v acc hacc pid pg hpid
      cases hret : Tape.addGradAll (t := t) acc pid pg with
      | error e =>
          rw [hret] at hhead
          simp only [Except.map] at hhead
          simp [List.foldlM, hret, hhead, Result.bind_error, Except.map]
      | ok acc1 =>
          rw [hret] at hhead
          simp only [Except.map] at hhead
          simp only [List.foldlM, hret, hhead, Result.bind_ok]
          exact foldlM_addGradAll_addNode_push t nd v tl acc1
            ((addGradAll_size hret).trans hacc)
            (fun hmem => hpids (List.mem_cons_of_mem _ hmem))

/-- A reverse step at a prefix node commutes with the push. -/
theorem backwardDenseFromStep_addNode_push (t : Tape V) (nd : Tape.Node V) (v : V) {id : Nat}
    (hid : id < t.nodes.size) (acc : Array V) (hacc : acc.size = t.nodes.size) :
    Tape.backwardDenseFromStep (t := (t.addNode nd).1) (acc.push v) id =
      Except.map (fun a => a.push v) (Tape.backwardDenseFromStep (t := t) acc id) := by
  have hnodePrev : Tape.getNode? (t := t) id = some (t.nodes[id]'hid) := by
    simp [Tape.getNode?, Array.getElem?_eq_getElem hid]
  have hnodeNext : Tape.getNode? (t := (t.addNode nd).1) id = some (t.nodes[id]'hid) := by
    rw [getNode?_addNode_of_lt t nd hid, hnodePrev]
  have hidAcc : id < acc.size := by simpa [hacc] using hid
  have hgetAcc : acc[id]? = some (acc[id]'hidAcc) := Array.getElem?_eq_getElem hidAcc
  have hgetAccPush : (acc.push v)[id]? = some (acc[id]'hidAcc) := Array.getElem?_push_lt hidAcc
  generalize t.nodes[id]'hid = nodeAt at hnodePrev hnodeNext
  rw [Tape.backwardDenseFromStep_eq, Tape.backwardDenseFromStep_eq]
  simp only [hnodePrev, hnodeNext, hgetAcc, hgetAccPush, Bind.bind, Except.bind, Pure.pure,
    Except.pure]
  cases hreq : nodeAt.requiresGrad with
  | false => simp [Except.map]
  | true =>
    simp only [Bool.true_eq_false, ite_false]
    by_cases hshape : GradValue.shape (acc[id]'hidAcc) = GradValue.shape nodeAt.value
    · simp only [dite_eq_left hshape]
      cases GradValue.check acc[id] nodeAt.value with
      | error e => rfl
      | ok u =>
        dsimp only
        cases hback : nodeAt.contributions id (GradValue.retag acc[id] nodeAt.value hshape) with
        | error e => rfl
        | ok contribs =>
          have hfold := foldlM_addGradAll_addNode_push t nd v contribs.toList acc hacc
            (fun hmem => Nat.lt_trans
              (Tape.Node.mem_contributions hback (by simpa using hmem)).1 hid)
          simp only [Array.foldlM_toList] at hfold
          exact hfold
    · simp [hshape, Except.map, throw, throwThe, MonadExceptOf.throw]

/-- The reverse loop over the prefix range commutes with the push. -/
theorem backwardDenseFromLoop_addNode_push (t : Tape V) (nd : Tape.Node V) (v : V) :
    ∀ (m : Nat), m ≤ t.nodes.size → ∀ (acc : Array V), acc.size = t.nodes.size →
      Tape.backwardDenseFromLoop (t := (t.addNode nd).1) m (acc.push v) =
        Except.map (fun a => a.push v) (Tape.backwardDenseFromLoop (t := t) m acc)
  | 0, _, _, _ => rfl
  | m + 1, hm, acc, hacc => by
      rw [Tape.backwardDenseFromLoop_succ, Tape.backwardDenseFromLoop_succ,
        backwardDenseFromStep_addNode_push t nd v (Nat.lt_of_succ_le hm) acc hacc]
      cases hstep : Tape.backwardDenseFromStep (t := t) acc m with
      | error e => rfl
      | ok acc1 =>
        exact backwardDenseFromLoop_addNode_push t nd v m (Nat.le_of_succ_le hm) acc1
          ((backwardDenseFromStep_size hstep).trans hacc)

end Push

/-- Context addition is associative. -/
theorem tensorPack_add_assoc : ∀ {Γ' : List Shape} (a b c : TensorPack ℝ Γ'),
    TensorPack.add (TensorPack.add a b) c = TensorPack.add a (TensorPack.add b c)
  | [], .nil, .nil, .nil => rfl
  | s :: Γ', .cons x xs, .cons y ys, .cons z zs => by
      show (Pack.cons (x + y + z) (TensorPack.add (TensorPack.add xs ys) zs) : TensorPack ℝ (s :: Γ')) =
        Pack.cons (x + (y + z)) (TensorPack.add xs (TensorPack.add ys zs))
      rw [tensorPack_add_assoc xs ys zs]
      congr 1
      apply Tensor.ext
      intro i
      simp [Tensor.add_def, add_assoc]

/-- The reverse step at a freshly appended node whose contributions fold to a context addition. -/
theorem backwardDenseFromStep_addNode {ss : List Shape} {τ : Shape}
    (t : VTape) (nd : VNode) (seedPrev contrib : TensorPack ℝ ss) (seedOut : Tensor ℝ τ)
    (hsize : t.nodes.size = ss.length)
    (hreqNd : nd.requiresGrad = true) {y : Tensor ℝ τ} (hval : nd.value = mkVal y)
    {cs : Array (Nat × VAny)}
    (hback : nd.contributions t.nodes.size (mkVal seedOut) = .ok cs)
    (hfold : cs.foldlM (fun acc2 (pid, pg) => Tape.addGradAll (t := t) acc2 pid pg)
        (liftPack seedPrev) = .ok (liftPack (TensorPack.add seedPrev contrib))) :
    Tape.backwardDenseFromStep (t := (t.addNode nd).1)
        ((liftPack seedPrev).push (mkVal seedOut)) t.nodes.size =
      .ok ((liftPack (TensorPack.add seedPrev contrib)).push (mkVal seedOut)) := by
  have hsizeArr : (liftPack seedPrev).size = t.nodes.size := by rw [size_liftPack, hsize]
  have hnodeLast : Tape.getNode? (t := (t.addNode nd).1) t.nodes.size = some nd := by
    simp [Tape.getNode?, Tape.addNode]
  have haccLast : ((liftPack seedPrev).push (mkVal seedOut))[t.nodes.size]?
      = some (mkVal seedOut) := by
    rw [← hsizeArr, Array.getElem?_push, ite_eq_left rfl]
  have hfoldLast :
      cs.foldlM (fun acc2 (pid, pg) => Tape.addGradAll (t := (t.addNode nd).1) acc2 pid pg)
        ((liftPack seedPrev).push (mkVal seedOut)) =
      .ok ((liftPack (TensorPack.add seedPrev contrib)).push (mkVal seedOut)) := by
    rw [← Array.foldlM_toList] at hfold ⊢
    rw [foldlM_addGradAll_addNode_push t nd (mkVal seedOut) cs.toList _ hsizeArr
      (fun h => (Tape.Node.mem_contributions hback (by simpa using h)).1), hfold]
    rfl
  rw [Tape.backwardDenseFromStep_eq]
  simp only [hnodeLast, haccLast, hreqNd, bind, Except.bind, pure, Except.pure,
    Bool.true_eq_false, ite_false]
  have hshape : GradValue.shape (mkVal seedOut) = GradValue.shape nd.value := by rw [hval]; rfl
  rw [dite_eq_left hshape]
  have hcheck : GradValue.check (mkVal seedOut) nd.value = .ok () := by rw [hval]; rfl
  have hretag : GradValue.retag (mkVal seedOut) nd.value hshape = mkVal seedOut := by
    obtain ⟨nm, val, own, rg, ps, ws, bk⟩ := nd
    dsimp only at hval
    subst hval
    rfl
  rw [hcheck, hretag]
  dsimp only
  rw [hback]
  exact hfoldLast

/-- **Inductive step of the eager link**, for any appended node whose contributions fold to the
    context addition of `vjp`. -/
theorem backwardDenseFrom_addNode {ss : List Shape} {τ : Shape}
    (t : VTape) (nd : VNode) (vjp : Tensor ℝ τ → TensorPack ℝ ss)
    (bp : TensorPack ℝ ss → TensorPack ℝ ss)
    (hsize : t.nodes.size = ss.length)
    (hreqNd : nd.requiresGrad = true) {y : Tensor ℝ τ} (hval : nd.value = mkVal y)
    (hbp : ∀ s : TensorPack ℝ ss,
      Tape.backwardDenseFrom (t := t) (liftPack s) = .ok (liftPack (bp s)))
    (hnd : ∀ (seedPrev : TensorPack ℝ ss) (seedOut : Tensor ℝ τ), ∃ cs,
      nd.contributions t.nodes.size (mkVal seedOut) = .ok cs ∧
      cs.foldlM (fun acc2 (pid, pg) => Tape.addGradAll (t := t) acc2 pid pg)
        (liftPack seedPrev) =
          .ok (liftPack (TensorPack.add seedPrev (vjp seedOut))))
    (seedPrev : TensorPack ℝ ss) (seedOut : Tensor ℝ τ) :
    Tape.backwardDenseFrom (t := (t.addNode nd).1)
        (liftPack (Pack.snoc seedPrev seedOut)) =
      .ok (liftPack (Pack.snoc (bp (TensorPack.add seedPrev (vjp seedOut))) seedOut)) := by
  obtain ⟨cs, hback, hfold⟩ := hnd seedPrev seedOut
  have hstepLast := backwardDenseFromStep_addNode t nd seedPrev (vjp seedOut) seedOut hsize
    hreqNd hval hback hfold
  generalize hsp : TensorPack.add seedPrev (vjp seedOut) = seedPrev' at hstepLast ⊢
  have htNextSize : (t.addNode nd).1.nodes.size = t.nodes.size + 1 := by simp [Tape.addNode]
  have hsizeCheck : (liftPack (Pack.snoc seedPrev seedOut)).size
      = (t.addNode nd).1.nodes.size := by
    simp [htNextSize, hsize]
  have hsizePrev' : (liftPack seedPrev').size = t.nodes.size := by simp [hsize]
  have hloopPrev : Tape.backwardDenseFromLoop (t := t) t.nodes.size (liftPack seedPrev')
      = .ok (liftPack (bp seedPrev')) := by
    have h := hbp seedPrev'
    unfold Tape.backwardDenseFrom at h
    rwa [ite_eq_left hsizePrev'] at h
  have hloopFinal : Tape.backwardDenseFromLoop (t := (t.addNode nd).1) t.nodes.size
        ((liftPack seedPrev').push (mkVal seedOut)) =
      .ok ((liftPack (bp seedPrev')).push (mkVal seedOut)) := by
    rw [backwardDenseFromLoop_addNode_push t nd (mkVal seedOut) t.nodes.size le_rfl _
      hsizePrev', hloopPrev]
    rfl
  unfold Tape.backwardDenseFrom
  rw [ite_eq_left hsizeCheck, htNextSize, liftPack_snoc,
    Tape.backwardDenseFromLoop_succ, hstepLast, Result.bind_ok, hloopFinal, liftPack_snoc]

/-- The shape-erased *list* view of a typed context. -/
def toAnyList : {Γ' : List Shape} → TensorPack ℝ Γ' → List Any
  | [], .nil => []
  | _ :: _, .cons x xs => mkAny x :: toAnyList xs

/-- The list view is the `toList` of the array view. -/
@[simp] theorem toList_erase :
    ∀ {Γ' : List Shape} (w : TensorPack ℝ Γ'), (TensorPack.erase w).toList = toAnyList w
  | [], .nil => rfl
  | _ :: Γ', .cons x xs => by
      simp [TensorPack.erase, toAnyList, mkAny, toList_erase xs]

/-- Adding the zero context changes nothing. -/
theorem tensorPack_add_zero :
    ∀ {Γ' : List Shape} (w : TensorPack ℝ Γ'), TensorPack.add w (TensorPack.fill 0) = w
  | [], .nil => rfl
  | s :: Γ', .cons x xs => by
      show Pack.cons (x + Tensor.full s (0 : ℝ)) (TensorPack.add xs (TensorPack.fill 0)) = _
      rw [tensorPack_add_zero xs]
      simp

/-- List-level: adding a one-hot context is a `List.set` at its slot. -/
theorem toAnyList_add_single :
    ∀ {Γ' : List Shape} {s : Shape} (w : TensorPack ℝ Γ') (c : Idx Γ' s) (u : Tensor ℝ s),
      toAnyList (TensorPack.add w (TensorPack.single c u))
        = (toAnyList w).set c.pos.val
            (mkAny (Pack.get w c.pos + Tensor.castShape u c.get_eq.symm))
  | s0 :: Γ', s, .cons x xs, ⟨⟨0, h0⟩, h⟩, u => by
      show toAnyList (Pack.cons (x + (Tensor.castShape u h.symm : Tensor ℝ s0))
              (TensorPack.add xs (TensorPack.fill 0)))
          = (mkAny x :: toAnyList xs).set 0 (mkAny (x + (Tensor.castShape u h.symm : Tensor ℝ s0)))
      rw [tensorPack_add_zero]
      rfl
  | s0 :: Γ', s, .cons x xs, ⟨⟨Nat.succ j, hj⟩, h⟩, u => by
      show toAnyList (Pack.cons (x + Tensor.full s0 (0 : ℝ))
              (TensorPack.add xs
                (TensorPack.single ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, by simpa using h⟩ u)))
          = (mkAny x :: toAnyList xs).set (j + 1) _
      have hx : x + Tensor.full s0 (0 : ℝ) = x := by simp
      rw [hx]
      show mkAny x :: toAnyList _ = mkAny x :: (toAnyList xs).set j _
      rw [toAnyList_add_single xs ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, by simpa using h⟩ u]
      rfl

/-- **The sparse accumulate**: one `addGradAll` at slot `c` of a context performs the one-hot
    context addition, when the node at `c` is live and holds a tensor of the slot's shape. -/
theorem addGradAll_erase_single {Γ' : List Shape} {s : Shape} (t : VTape)
    (c : Idx Γ' s) (u : Tensor ℝ s) (node : VNode)
    (hn : t.getNode? c.pos.val = some node) (hrg : node.requiresGrad = true)
    {v : Tensor ℝ (Γ'.get c.pos)} (hs : node.value = mkVal v) (w : TensorPack ℝ Γ') :
    Tape.addGradAll (t := t) (liftPack w) c.pos.val (mkVal u)
      = .ok (liftPack (TensorPack.add w (TensorPack.single c u))) := by
  obtain ⟨i, h⟩ := c
  subst h
  obtain ⟨nm, val, own, rg, ps, ws, bk⟩ := node
  dsimp only at hs hrg
  subst hs hrg
  have harr : (liftPack w)[i.val]? = some (mkVal (Pack.get w i)) := liftPack_getElem? w i
  have hres : liftPack (TensorPack.add w (TensorPack.single ⟨i, rfl⟩ u))
      = (liftPack w).setIfInBounds i.val (mkVal (Pack.get w i + u)) := by
    apply Array.ext'
    simp [liftPack, toAnyList_add_single, List.map_set, mkVal]
  rw [hres, addGradAll_eq]
  simp only [hn, harr, Bool.true_eq_false, ↓reduceIte]
  have hshape : GradValue.shape (mkVal u) = GradValue.shape (mkVal v) := rfl
  have hex : GradValue.shape (mkVal (Pack.get w i)) = GradValue.shape (mkVal v) := rfl
  rw [dite_eq_left hshape]
  show Except.bind (Except.ok ()) _ = _
  dsimp only [Except.bind]
  rw [dite_eq_left hex]
  show Except.map _ (Tape.Value.tensor <$> SomeTensor.add (mkAny (Pack.get w i)) (mkAny u)) = _
  simp [mkAny, SomeTensor.add, SomeTensor.ofTensor, Except.map, mkVal]
  rfl

/-- What the reverse-pass induction carries about a tape recording the context `ctx`. -/
structure TapeInv {ss : List Shape} (t : VTape) (ctx : TensorPack ℝ ss)
    (bp : TensorPack ℝ ss → TensorPack ℝ ss) : Prop where
  size : t.nodes.size = ss.length
  req : ∀ i (hi : i < t.nodes.size), (t.nodes[i]'hi).requiresGrad = true
  vals : t.nodes.map (fun n => n.value) = liftPack ctx
  bp_eq : ∀ s : TensorPack ℝ ss,
    Tape.backwardDenseFrom (t := t) (liftPack s) = .ok (liftPack (bp s))

/-- Appending a live node whose contributions fold to the context addition of `vjp` keeps the
    invariant, with the `snoc` reverse program. -/
theorem TapeInv.addNode {ss : List Shape} {τ : Shape} {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp)
    (nd : VNode) (y : Tensor ℝ τ) (vjp : Tensor ℝ τ → TensorPack ℝ ss)
    (hreqNd : nd.requiresGrad = true) (hval : nd.value = mkVal y)
    (hnd : ∀ (seedPrev : TensorPack ℝ ss) (seedOut : Tensor ℝ τ), ∃ cs,
      nd.contributions t.nodes.size (mkVal seedOut) = .ok cs ∧
      cs.foldlM (fun acc2 (pid, pg) => Tape.addGradAll (t := t) acc2 pid pg)
        (liftPack seedPrev) =
          .ok (liftPack (TensorPack.add seedPrev (vjp seedOut)))) :
    TapeInv (t.addNode nd).1 (Pack.snoc ctx y)
      (fun seed => Pack.snoc
        (bp (TensorPack.add (Pack.unsnoc seed).1 (vjp (Pack.unsnoc seed).2)))
        (Pack.unsnoc seed).2) := by
  have hnodes : (t.addNode nd).1.nodes = t.nodes.push nd := by simp [Tape.addNode]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hnodes, h.size]
  · intro i hi
    simp only [hnodes, Array.getElem_push]
    split
    · exact h.req i _
    · exact hreqNd
  · simp [hnodes, h.vals, hval, liftPack_snoc]
  · intro s
    have hs : s = Pack.snoc (Pack.unsnoc s).1 (Pack.unsnoc s).2 := (Pack.snoc_unsnoc s).symm
    conv_lhs => rw [hs]
    exact backwardDenseFrom_addNode t nd vjp bp h.size hreqNd hval h.bp_eq hnd _ _

/-- The invariant transported along an equation of shape lists. -/
theorem TapeInv.cast {ss ss' : List Shape} (e : ss = ss') {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp) :
    TapeInv t (Pack.cast e ctx) (fun s => Pack.cast e (bp (Pack.cast e.symm s))) := by
  subst e
  simpa using h

/-- The reverse program may be replaced by an equal one. -/
theorem TapeInv.congr {ss : List Shape} {t : VTape} {ctx ctx' : TensorPack ℝ ss}
    {bp bp' : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp)
    (hctx : ctx = ctx') (hbp : ∀ s, bp s = bp' s) : TapeInv t ctx' bp' := by
  subst hctx
  obtain rfl : bp = bp' := funext hbp
  exact h

/-- Appending a leaf keeps the invariant: the leaf's cotangent stays where the seed puts it. -/
theorem TapeInv.leaf {ss : List Shape} {τ : Shape} {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp) (y : Tensor ℝ τ)
    (name : Option String) :
    TapeInv (CpuTape.leaf t y name).1 (Pack.snoc ctx y)
      (fun seed => Pack.snoc (bp (Pack.unsnoc seed).1) (Pack.unsnoc seed).2) := by
  refine (h.addNode (Tape.Node.leaf (mkVal y) name true) y (fun _ => TensorPack.fill 0) rfl rfl
    (fun sp so => ⟨#[], Tape.Node.contributions_leaf _ _ _ _ _, ?_⟩)).congr rfl
    (fun s => by simp only [tensorPack_add_zero])
  rw [tensorPack_add_zero]
  rfl

/-- The empty tape satisfies the invariant of the empty context. -/
theorem tapeInv_empty : TapeInv (Tape.empty : VTape) (Pack.nil : TensorPack ℝ []) id :=
  ⟨rfl, fun i hi => absurd hi (by simp [Tape.empty]), by simp [Tape.empty, liftPack, TensorPack.erase],
    fun s => by
      cases s
      unfold Tape.backwardDenseFrom
      rw [ite_eq_left (by simp [Tape.empty])]
      rfl⟩

/-- Record every tensor of `x` as a leaf of the eager tape, in order. -/
def addLeaves (t : VTape) : {Γ : List Shape} → TensorPack ℝ Γ → VTape
  | [], .nil => t
  | _ :: _, .cons x xs => addLeaves (CpuTape.leaf t x).1 xs

/-- `addLeaves` appends one leaf per tensor. -/
theorem addLeaves_nodes : ∀ {Γ : List Shape} (t : VTape) (x : TensorPack ℝ Γ),
    (addLeaves t x).nodes = t.nodes ++ (liftPack x).map (fun v => Tape.Node.leaf v none true)
  | [], t, .nil => by simp [addLeaves, liftPack, TensorPack.erase]
  | _ :: _, t, .cons x xs => by
      rw [addLeaves, addLeaves_nodes]
      simp [CpuTape.leaf, Tape.leaf, Tape.addNode, liftPack, TensorPack.erase_cons]

/-- On a tape of leaves the reverse loop returns the seed. -/
theorem backwardDenseFromLoop_leaves {Γ : List Shape} (t : VTape) (x s : TensorPack ℝ Γ)
    (hnodes : t.nodes = (liftPack x).map (fun v => Tape.Node.leaf v none true)) :
    ∀ m, m ≤ Γ.length →
      Tape.backwardDenseFromLoop (t := t) m (liftPack s) = .ok (liftPack s)
  | 0, _ => rfl
  | m + 1, hm => by
      have hnode : t.getNode? m =
          some (Tape.Node.leaf (mkVal (Pack.get x ⟨m, hm⟩)) none true) := by
        have := liftPack_getElem? x ⟨m, hm⟩
        simp only at this
        simp [Tape.getNode?, hnodes, Array.getElem?_map, this]
      have hacc : (liftPack s)[m]? = some (mkVal (Pack.get s ⟨m, hm⟩)) :=
        liftPack_getElem? s ⟨m, hm⟩
      have hstep : Tape.backwardDenseFromStep (t := t) (liftPack s) m = .ok (liftPack s) := by
        rw [Tape.backwardDenseFromStep_eq]
        simp only [hnode, hacc, bind, Except.bind, pure, Except.pure]
        have hshape : GradValue.shape (mkVal (Pack.get s ⟨m, hm⟩)) = GradValue.shape
            (Tape.Node.leaf (mkVal (Pack.get x ⟨m, hm⟩)) none true).value := rfl
        rw [ite_eq_right (show ¬ ((Tape.Node.leaf (mkVal (Pack.get x ⟨m, hm⟩)) none
          true).requiresGrad = false) by simp [Tape.Node.leaf]), dite_eq_left hshape]
        simp only [Tape.Node.contributions_leaf]
        rfl
      rw [Tape.backwardDenseFromLoop_succ, hstep]
      exact backwardDenseFromLoop_leaves t x s hnodes m (Nat.le_of_succ_le hm)

/-- The leaves of `x` satisfy the invariant with the identity reverse program. -/
theorem tapeInv_leaves {Γ : List Shape} (x : TensorPack ℝ Γ) :
    TapeInv (addLeaves (Tape.empty : VTape) x) x id := by
  have hnodes : (addLeaves (Tape.empty : VTape) x).nodes =
      (liftPack x).map (fun v => Tape.Node.leaf v none true) := by
    simp [addLeaves_nodes, Tape.empty]
  have hsize : (addLeaves (Tape.empty : VTape) x).nodes.size = Γ.length := by simp [hnodes]
  refine ⟨hsize, ?_, ?_, ?_⟩
  · intro i hi
    simp [hnodes, Tape.Node.leaf]
  · simp [hnodes, Tape.Node.leaf, Function.comp_def]
  · intro s
    unfold Tape.backwardDenseFrom
    rw [ite_eq_left (by simp [hsize]), hsize]
    exact backwardDenseFromLoop_leaves _ x s hnodes _ le_rfl

/-- **One recorded operator.** A successful `Tape.apply` of a one-output operator without an
    alias keeps the invariant, once its emitted contributions fold to the addition of `vjp`. -/
theorem TapeInv.apply {ss : List Shape} {τ : Shape} {ins : List Port} {t t' : VTape}
    {ctx : TensorPack ℝ ss} {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp)
    {name : String} {op : Op ins [.value τ]} {args : Tape.Args (Tensor ℝ ·) ins}
    {o : Tape.Outs [.value τ]} {rule : Op.Rule ℝ ins [.value τ]} {xs : Port.Values ℝ ins}
    (hop : Tape.apply t name op args = .ok (t', o))
    (hspec : op.rule? (α := ℝ) = some rule) (hxs : Tape.Args.read t ins args = .ok xs)
    (halias : Tape.aliasOf rule (Port.Args.refs id ins args) = none)
    (hflag : ((List.finRange ins.length).any fun i =>
      Port.Flags.isSet ins (Tape.Args.flags t ins args) i) = true)
    (vjp : Tensor ℝ τ → TensorPack ℝ ss)
    (hfold : ∀ (seedPrev : TensorPack ℝ ss) (seedOut : Tensor ℝ τ),
      (Tape.emit rule (Port.Args.refs id ins args)
          (Port.Tangents.select ins (Tape.Args.flags t ins args)
            (rule.backward xs (seedOut, ())))).foldlM
        (fun acc2 (pid, pg) => Tape.addGradAll (t := t) acc2 pid pg)
        (liftPack seedPrev) =
          .ok (liftPack (TensorPack.add seedPrev (vjp seedOut)))) :
    TapeInv t' (Pack.snoc ctx (rule.forward xs).1)
      (fun seed => Pack.snoc
        (bp (TensorPack.add (Pack.unsnoc seed).1 (vjp (Pack.unsnoc seed).2)))
        (Pack.unsnoc seed).2) := by
  have ht : t' = (t.addNode (Tape.recordedNode name rule (Port.Args.refs id ins args)
      (Tape.Args.reads ins args).toArray (Tape.Args.flags t ins args)
      (Tape.prepared rule (Port.Args.refs id ins args) xs (Tape.Args.flags t ins args))
      (mkAny (rule.forward xs).1))).1 := by
    rw [Tape.apply_tape hop hspec hxs]
    rfl
  subst ht
  refine h.addNode _ _ vjp hflag rfl (fun sp so => ⟨_, ?_, hfold sp so⟩)
  rw [show t.nodes.size = t.size from rfl, Tape.recordedNode_contributions hxs,
    Tape.prepared_of_aliasOf_eq_none halias]
  simp [Tape.seed, Tape.seedAt, Tape.requireGrad, List.TProd.mapM, mkAny,
    SomeTensor.ofTensor, SomeTensor.cast, bind, Except.bind, pure, Except.pure, Except.map]
  exact congrArg _ (rule.prepare_eq _ _ _)

/-- Under the invariant, slot `i` of the tape stores the context entry. -/
theorem TapeInv.getNode? {ss : List Shape} {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp) (i : Fin ss.length) :
    ∃ node : VNode, t.getNode? i.val = some node ∧ node.requiresGrad = true ∧
      node.value = mkVal (Pack.get ctx i) := by
  have hi : i.val < t.nodes.size := by rw [h.size]; exact i.isLt
  refine ⟨t.nodes[i.val], by simp [Tape.getNode?, hi], h.req _ hi, ?_⟩
  have hv := congrArg (fun a => a[i.val]?) h.vals
  simp only [Array.getElem?_map, liftPack_getElem?] at hv
  simpa [hi] using hv

/-- Under the invariant, a value port reads the context entry. -/
theorem TapeInv.requireValue {ss : List Shape} {s : Shape} {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp) (idx : Idx ss s) :
    Tape.requireValue (s := s) t idx.pos.val = .ok (TensorPack.getIdx ctx idx) := by
  obtain ⟨node, hn, -, hv⟩ := h.getNode? idx.pos
  obtain ⟨i, hi⟩ := idx
  subst hi
  simp [Tape.requireValue, Tape.getValue?, hn, hv, mkAny, SomeTensor.ofTensor, SomeTensor.cast,
    TensorPack.getIdx]
  rfl

/-- Under the invariant, every parent needs a gradient. -/
theorem TapeInv.flag {ss : List Shape} {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp) (i : Fin ss.length) :
    (t.getNode? i.val).any (·.requiresGrad) = true := by
  obtain ⟨node, hn, hr, -⟩ := h.getNode? i
  simp [hn, hr]

/-- Under the invariant, one accumulate at `idx` is the one-hot context addition. -/
theorem TapeInv.addGradAll {ss : List Shape} {s : Shape} {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp) (idx : Idx ss s)
    (u : Tensor ℝ s) (w : TensorPack ℝ ss) :
    Tape.addGradAll (t := t) (liftPack w) idx.pos.val (mkVal u)
      = .ok (liftPack (TensorPack.add w (TensorPack.single idx u))) := by
  obtain ⟨node, hn, hr, hv⟩ := h.getNode? idx.pos
  exact addGradAll_erase_single t idx u node hn hr hv w

/-- The dense VJP of a one-input arm scatters its input gradient at the argument's slot. -/
theorem dense_emit_unary {ss : List Shape} {σ : Shape} (idx : Idx ss σ) (g : Tensor ℝ σ) :
    (ResolvedArgs.emit (ins := [.value σ]) (List.finRange 1) ((idx, ()) : ResolvedArgs ℝ Unit ss [.value σ])
      (Port.Tangents.select [.value σ] (Port.Flags.all _) (g, ()))).dense ()
      = TensorPack.single idx g := by
  simp [ResolvedArgs.emit, ResolvedArgs.contributions, ResolvedArgs.contribution?,
    Port.Tangents.select, Port.select, Port.Flags.all, List.finRange, List.TProd.zipWith,
    List.TProd.toList, Tape.Contributions.dense_single]

/-- The dense VJP of a two-input arm adds its input gradients at the arguments' slots. -/
theorem dense_emit_binary {ss : List Shape} {σ₁ σ₂ : Shape} (a : Idx ss σ₁) (b : Idx ss σ₂)
    (ga : Tensor ℝ σ₁) (gb : Tensor ℝ σ₂) :
    (ResolvedArgs.emit (ins := [.value σ₁, .value σ₂]) (List.finRange 2)
      ((a, b, ()) : ResolvedArgs ℝ Unit ss [.value σ₁, .value σ₂])
      (Port.Tangents.select [.value σ₁, .value σ₂] (Port.Flags.all _) (ga, gb, ()))).dense ()
      = TensorPack.add (TensorPack.single a ga) (TensorPack.single b gb) := by
  simp [ResolvedArgs.emit, ResolvedArgs.contributions, ResolvedArgs.contribution?,
    Port.Tangents.select, Port.select, Port.Flags.all, List.finRange, List.TProd.zipWith,
    List.TProd.toList, Tape.Contributions.dense_single, Tape.Contributions.dense_add]

/-- **A recorded unary operator** keeps the invariant with the `ofArm` node's VJP. -/
theorem TapeInv.unary {ss : List Shape} {σ τ : Shape} {t t' : VTape}
    {ctx : TensorPack ℝ ss} {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp)
    {name : String} {op : Op [.value σ] [.value τ]} {id : Nat}
    (hr : (op.rule? (α := ℝ)).isSome = true) (idx : Idx ss σ)
    (hop : CpuTape.unary t name op idx.pos.val = .ok (t', id))
    (halias : Tape.aliasOf ((op.rule? (α := ℝ)).get hr) [some idx.pos.val] = none)
    (horder : ((op.rule? (α := ℝ)).get hr).order = List.finRange 1) :
    TapeInv t'
      (Pack.snoc ctx ((((op.rule? (α := ℝ)).get hr).forward (TensorPack.getIdx ctx idx, ())).1))
      (fun seed => Pack.snoc
        (bp (TensorPack.add (Pack.unsnoc seed).1
          ((ResolvedArgs.emit (ins := [.value σ]) (List.finRange 1)
            ((idx, ()) : ResolvedArgs ℝ Unit ss [.value σ])
            (Port.Tangents.select [.value σ] (Port.Flags.all _)
              (((op.rule? (α := ℝ)).get hr).backward (TensorPack.getIdx ctx idx, ())
                ((Pack.unsnoc seed).2, ())))).dense ())))
        (Pack.unsnoc seed).2) := by
  have hspec : op.rule? (α := ℝ) = some ((op.rule? (α := ℝ)).get hr) := by simp
  have hxs : Tape.Args.read t [.value σ] (idx.pos.val, ()) = .ok (TensorPack.getIdx ctx idx, ()) := by
    simp [Tape.Args.read, List.TProd.mapM, Tape.Arg.read, h.requireValue idx, bind, Except.bind,
      pure, Except.pure]
  simp only [CpuTape.unary, bind, Except.bind] at hop
  cases hap : Tape.apply t name op (idx.pos.val, ()) with
  | error e => rw [hap] at hop; cases hop
  | ok r =>
    obtain ⟨t'', o⟩ := r
    rw [hap] at hop
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, -⟩ := hop
    refine h.apply hap hspec hxs halias ?_
      (fun δ => (ResolvedArgs.emit (ins := [.value σ]) (List.finRange 1)
        ((idx, ()) : ResolvedArgs ℝ Unit ss [.value σ])
        (Port.Tangents.select [.value σ] (Port.Flags.all _)
          (((op.rule? (α := ℝ)).get hr).backward (TensorPack.getIdx ctx idx, ())
            (δ, ())))).dense ()) ?_
    · simp [Tape.Args.flags, List.TProd.map, Tape.Arg.requiresGrad, Port.Flags.isSet,
        h.flag idx.pos, List.finRange]
    · intro sp so
      have hemit : ∀ gs : Port.Tangents ℝ [.value σ],
          Tape.emit ((op.rule? (α := ℝ)).get hr)
            (Port.Args.refs _root_.id [.value σ] ((idx.pos.val, ()) : Tape.Args (Tensor ℝ ·) [.value σ]))
            (Port.Tangents.select (α := ℝ) [.value σ]
              (Tape.Args.flags t [.value σ] (idx.pos.val, ())) gs)
          = #[(idx.pos.val, mkVal gs.1)] := by
        rintro ⟨g, ⟨⟩⟩
        simp [Tape.emit, horder, Port.Args.refs, List.TProd.toList, Port.Slot.ref?, Tape.Args.flags, List.TProd.map,
          Tape.Arg.requiresGrad, h.flag idx.pos, Port.Tangents.select, Port.select,
          List.TProd.zipWith, Tape.gradContributions, Tape.gradContribution?, List.finRange, mkAny]
      rw [hemit]
      obtain ⟨g, ⟨⟩⟩ := ((op.rule? (α := ℝ)).get hr).backward (TensorPack.getIdx ctx idx, ()) (so, ())
      rw [dense_emit_unary]
      simp only [List.foldlM_toArray, List.foldlM_cons, List.foldlM_nil, h.addGradAll,
        Result.bind_ok]
      rfl

/-- **A recorded binary operator** keeps the invariant with the `ofArm` node's VJP. -/
theorem TapeInv.binary {ss : List Shape} {σ₁ σ₂ τ : Shape} {t t' : VTape}
    {ctx : TensorPack ℝ ss} {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp)
    {name : String} {op : Op [.value σ₁, .value σ₂] [.value τ]} {id : Nat}
    (hr : (op.rule? (α := ℝ)).isSome = true) (a : Idx ss σ₁) (b : Idx ss σ₂)
    (hop : CpuTape.binary t name op a.pos.val b.pos.val = .ok (t', id))
    (halias : Tape.aliasOf ((op.rule? (α := ℝ)).get hr) [some a.pos.val, some b.pos.val] = none)
    (horder : ((op.rule? (α := ℝ)).get hr).order = List.finRange 2) :
    TapeInv t'
      (Pack.snoc ctx ((((op.rule? (α := ℝ)).get hr).forward
        (TensorPack.getIdx ctx a, TensorPack.getIdx ctx b, ())).1))
      (fun seed => Pack.snoc
        (bp (TensorPack.add (Pack.unsnoc seed).1
          ((ResolvedArgs.emit (ins := [.value σ₁, .value σ₂]) (List.finRange 2)
            ((a, b, ()) : ResolvedArgs ℝ Unit ss [.value σ₁, .value σ₂])
            (Port.Tangents.select [.value σ₁, .value σ₂] (Port.Flags.all _)
              (((op.rule? (α := ℝ)).get hr).backward
                (TensorPack.getIdx ctx a, TensorPack.getIdx ctx b, ())
                ((Pack.unsnoc seed).2, ())))).dense ())))
        (Pack.unsnoc seed).2) := by
  have hspec : op.rule? (α := ℝ) = some ((op.rule? (α := ℝ)).get hr) := by simp
  have hxs : Tape.Args.read t [.value σ₁, .value σ₂] (a.pos.val, b.pos.val, ())
      = .ok (TensorPack.getIdx ctx a, TensorPack.getIdx ctx b, ()) := by
    simp [Tape.Args.read, List.TProd.mapM, Tape.Arg.read, h.requireValue a, h.requireValue b,
      bind, Except.bind, pure, Except.pure]
  simp only [CpuTape.binary, bind, Except.bind] at hop
  cases hap : Tape.apply t name op (a.pos.val, b.pos.val, ()) with
  | error e => rw [hap] at hop; cases hop
  | ok r =>
    obtain ⟨t'', o⟩ := r
    rw [hap] at hop
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, -⟩ := hop
    refine h.apply hap hspec hxs halias ?_
      (fun δ => (ResolvedArgs.emit (ins := [.value σ₁, .value σ₂]) (List.finRange 2)
        ((a, b, ()) : ResolvedArgs ℝ Unit ss [.value σ₁, .value σ₂])
        (Port.Tangents.select [.value σ₁, .value σ₂] (Port.Flags.all _)
          (((op.rule? (α := ℝ)).get hr).backward
            (TensorPack.getIdx ctx a, TensorPack.getIdx ctx b, ()) (δ, ())))).dense ()) ?_
    · simp [Tape.Args.flags, List.TProd.map, Tape.Arg.requiresGrad, Port.Flags.isSet,
        h.flag a.pos, List.finRange]
    · intro sp so
      have hemit : ∀ gs : Port.Tangents ℝ [.value σ₁, .value σ₂],
          Tape.emit ((op.rule? (α := ℝ)).get hr)
            (Port.Args.refs _root_.id [.value σ₁, .value σ₂]
              ((a.pos.val, b.pos.val, ()) : Tape.Args (Tensor ℝ ·) [.value σ₁, .value σ₂]))
            (Port.Tangents.select (α := ℝ) [.value σ₁, .value σ₂]
              (Tape.Args.flags t [.value σ₁, .value σ₂] (a.pos.val, b.pos.val, ())) gs)
          = #[(a.pos.val, mkVal gs.1), (b.pos.val, mkVal gs.2.1)] := by
        rintro ⟨ga, gb, ⟨⟩⟩
        simp [Tape.emit, horder, Port.Args.refs, List.TProd.toList, Port.Slot.ref?, Tape.Args.flags, List.TProd.map,
          Tape.Arg.requiresGrad, h.flag a.pos, h.flag b.pos, Port.Tangents.select, Port.select,
          List.TProd.zipWith, Tape.gradContributions, Tape.gradContribution?, List.finRange, mkAny]
      rw [hemit]
      obtain ⟨ga, gb, ⟨⟩⟩ := ((op.rule? (α := ℝ)).get hr).backward
        (TensorPack.getIdx ctx a, TensorPack.getIdx ctx b, ()) (so, ())
      rw [dense_emit_binary]
      simp only [List.foldlM_toArray, List.foldlM_cons, List.foldlM_nil, h.addGradAll,
        Result.bind_ok]
      rw [← tensorPack_add_assoc]
      rfl

/-- A rule without an alias rule never records an aliased node. -/
theorem aliasOf_eq_none {ins outs : List Port} {rule : Op.Rule ℝ ins outs}
    (h : rule.alias? = none) (ids : List (Option Nat)) : Tape.aliasOf rule ids = none := by
  simp [Tape.aliasOf, h]

/-- **Provenance**: `t` was recorded with `Tape.apply`, one node per graph node, from the leaves
    of `x`. Each recorded operator has no alias at its parents and emits in port order. -/
inductive EagerBuilds {Γ : List Shape} :
    {ss : SnocList Shape} → PGraph Γ ss → TensorPack ℝ Γ → VTape → Prop
  | nil (x : TensorPack ℝ Γ) :
      EagerBuilds .nil x (addLeaves (Tape.empty : VTape) x)
  | unary {ss : SnocList Shape} {σ τ : Shape} {g : PGraph Γ ss} {x : TensorPack ℝ Γ}
      {t t' : VTape} {id : Nat} {name : String} {op : Op [.value σ] [.value τ]}
      (hr : (op.rule? (α := ℝ)).isSome = true) (idx : Idx (Γ ++ ss) σ)
      {jvp : Port.Values ℝ [.value σ] → Port.Tangents ℝ [.value σ] → Tensor ℝ τ}
      (adj : ∀ xs dxs (δ : Tensor ℝ τ), Tensor.dotProduct (jvp xs dxs) δ =
        Port.Tangents.dot [.value σ] dxs (((op.rule? (α := ℝ)).get hr).backward xs (δ, ())))
      (hg : EagerBuilds g x t)
      (hop : CpuTape.unary t name op idx.pos.val = .ok (t', id))
      (halias : Tape.aliasOf ((op.rule? (α := ℝ)).get hr) [some idx.pos.val] = none)
      (horder : ((op.rule? (α := ℝ)).get hr).order = List.finRange 1) :
      EagerBuilds (.snoc g (Tape.LawfulNode.ofArm op hr (idx, ()) adj)) x t'
  | binary {ss : SnocList Shape} {σ₁ σ₂ τ : Shape} {g : PGraph Γ ss} {x : TensorPack ℝ Γ}
      {t t' : VTape} {id : Nat} {name : String} {op : Op [.value σ₁, .value σ₂] [.value τ]}
      (hr : (op.rule? (α := ℝ)).isSome = true) (a : Idx (Γ ++ ss) σ₁) (b : Idx (Γ ++ ss) σ₂)
      {jvp : Port.Values ℝ [.value σ₁, .value σ₂] → Port.Tangents ℝ [.value σ₁, .value σ₂] →
        Tensor ℝ τ}
      (adj : ∀ xs dxs (δ : Tensor ℝ τ), Tensor.dotProduct (jvp xs dxs) δ =
        Port.Tangents.dot [.value σ₁, .value σ₂] dxs
          (((op.rule? (α := ℝ)).get hr).backward xs (δ, ())))
      (hg : EagerBuilds g x t)
      (hop : CpuTape.binary t name op a.pos.val b.pos.val = .ok (t', id))
      (halias : Tape.aliasOf ((op.rule? (α := ℝ)).get hr) [some a.pos.val, some b.pos.val] = none)
      (horder : ((op.rule? (α := ℝ)).get hr).order = List.finRange 2) :
      EagerBuilds (.snoc g (Tape.LawfulNode.ofArm op hr (a, b, ()) adj)) x t'

/-- An eagerly recorded tape satisfies the invariant of its graph. -/
theorem EagerBuilds.inv {Γ : List Shape} : ∀ {ss : SnocList Shape} {g : PGraph Γ ss}
    {x : TensorPack ℝ Γ} {t : VTape}, EagerBuilds g x t →
    TapeInv t (g.toData.eval x ()) (g.toData.backpropAllCtx x ()) := by
  intro ss g x t hb
  induction hb with
  | nil x =>
    exact ((tapeInv_leaves x).cast (List.append_nil Γ).symm).congr rfl (fun s => by simp; rfl)
  | unary hr idx adj hg hop halias horder ih =>
    exact ((ih.unary hr idx hop halias horder).cast (SnocList.append_toList_snoc _ _ _)).congr
      rfl (fun s => rfl)
  | binary hr a b adj hg hop halias horder ih =>
    exact ((ih.binary hr a b hop halias horder).cast (SnocList.append_toList_snoc _ _ _)).congr
      rfl (fun s => rfl)

/-- On an eagerly recorded tape the dense reverse pass is the graph's reverse program. -/
theorem backwardDenseFrom_eager {Γ : List Shape} {ss : SnocList Shape} {g : PGraph Γ ss}
    {x : TensorPack ℝ Γ} {t : VTape} (hb : EagerBuilds g x t) (seed : TensorPack ℝ (Γ ++ ss)) :
    Tape.backwardDenseFrom (t := t) (liftPack seed) =
      .ok (liftPack (g.toData.backpropAllCtx x () seed)) :=
  hb.inv.bp_eq seed

/-- The eager tape stores, slot by slot, the values of `evalVec` as tensors. -/
def EagerForwardSim {Γ : List Shape} {ss : SnocList Shape} (g : PGraph Γ ss) (xV : CtxVec Γ)
    (t : VTape) : Prop :=
  t.nodes.size = (Γ ++ ss).length ∧
  ∀ i : Fin (Γ ++ ss).length, t.getValue? i.val = some (.tensor (ctxSlotValue g xV i))

/-- An eagerly recorded tape forward-simulates its graph. -/
theorem forwardSim_eager {Γ : List Shape} {ss : SnocList Shape} {g : PGraph Γ ss}
    {x : TensorPack ℝ Γ} {t : VTape} (hb : EagerBuilds g x t) :
    EagerForwardSim g (TensorPack.toVec x) t := by
  refine ⟨hb.inv.size, ?_⟩
  intro i
  obtain ⟨node, hn, -, hv⟩ := hb.inv.getNode? i
  simp only [Tape.getValue?, hn, Option.map_some, hv, ctxSlotValue]
  rw [GraphData.evalVec_flattenCtx, CtxVec.getBlock_toVec, Tensor.ofVec_toVec]

/-- **Pointwise eager endpoint**: on an eagerly recorded tape the dense reverse pass succeeds with
    tensor gradients and its `Γ`-prefix realises `(fderiv ℝ evalVec x)† seed`. -/
theorem direct_PR_soundness_eager_at {Γ : List Shape} {ss : SnocList Shape}
    (g : PGraph Γ ss) (x : TensorPack ℝ Γ)
    (hg : GraphData.FDerivCorrectAt (Γ := Γ) g.toData () (TensorPack.toVec x))
    {t : VTape} (hb : EagerBuilds g x t) (seed : TensorPack ℝ (Γ ++ ss)) :
    ∃ out : Array Any,
      Tape.backwardDenseFrom (t := t) (grads0 := liftPack seed) =
        .ok (out.map Tape.Value.tensor) ∧
      ArrCorr ((fderiv ℝ (g.toData.evalVec ()) (TensorPack.toVec x)).adjoint
          (TensorPack.toVec seed))
        (out.extract 0 Γ.length) := by
  obtain ⟨-, h2⟩ := Tape.Graph.backwardDenseFrom_eq_fderiv g x () seed hg
  refine ⟨_, backwardDenseFrom_eager hb seed, ?_⟩
  rw [toAnyArray_extract_takeLeft, ← h2]
  exact arrCorr_toVec _

/-- **The eager endpoint** for an everywhere-differentiable graph. -/
theorem direct_PR_soundness_eager {Γ : List Shape} {ss : SnocList Shape}
    (g : PGraph Γ ss) (hg : GraphData.FDerivCorrect (Γ := Γ) g.toData ())
    (x : TensorPack ℝ Γ) {t : VTape} (hb : EagerBuilds g x t)
    (seed : TensorPack ℝ (Γ ++ ss)) :
    ∃ out : Array Any,
      Tape.backwardDenseFrom (t := t) (grads0 := liftPack seed) =
        .ok (out.map Tape.Value.tensor) ∧
      ArrCorr ((fderiv ℝ (g.toData.evalVec ()) (TensorPack.toVec x)).adjoint
          (TensorPack.toVec seed))
        (out.extract 0 Γ.length) :=
  direct_PR_soundness_eager_at g x (hg.at _) hb seed

end PRSim
