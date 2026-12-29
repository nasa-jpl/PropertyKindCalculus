/-
# Eager-tape provenance: the fderiv endpoint for tapes recorded with `Tape.apply`

`PRSimulation.lean` proves the fderiv endpoint for the *lowered* tape `GraphData.toTape`. This
module proves it for the tape a program actually records, one `Tape.apply` at a time.

* `TapeInv t ctx bp` is what the reverse-pass induction carries: the tape has one live node per
  context entry, stores `ctx` as tensor values (`Tape.Value.tensor`), and its dense reverse pass
  computes `bp`.
* `TapeInv.apply` is the step for one recorded operator with a single value output and no alias
  rule in effect. `TapeInv.unary` and `TapeInv.binary` instantiate it for `CpuTape.unary` and
  `CpuTape.binary`, with the VJP of the operator's `LawfulNode.ofArm` node.
* `EagerBuilds g x t` relates the recorded tape `t` to the graph `g` of `ofArm` nodes.
* `direct_PR_soundness_eager`: on such a tape the dense reverse pass succeeds and the `Γ`-prefix
  of its output realises `(fderiv ℝ evalVec x)† seed`. `forwardSim_eager` is the forward half.

Each recorded operator carries two hypotheses about its rule: no alias applies at its parents
(`min x x` and `max x x` record one parent, which is a different node), and the rule emits its
contributions in port order.
-/

module

public import PropertyKindCalculus.Uncertainty.Experiments.PRSimulation

@[expose] public noncomputable section Blanket

open TorchLean TorchLean.Tensor TorchLean.Tape PropertyKindCalculus.Paradigm

namespace PRSim

/-- Context addition is associative (through vectorization). -/
theorem tensorPack_add_assoc {Γ' : List Shape} (a b c : TensorPack ℝ Γ') :
    TensorPack.add (TensorPack.add a b) c = TensorPack.add a (TensorPack.add b c) := by
  have h : TensorPack.toVec (TensorPack.add (TensorPack.add a b) c)
      = TensorPack.toVec (TensorPack.add a (TensorPack.add b c)) := by
    simp only [TensorPack.toVec_add, add_assoc]
  simpa using congrArg (TensorPack.ofVec (Γ := Γ')) h

/-! ## The dense sweep on a tape extended by one node, for any gradient carrier -/

section Push

variable {V : Type} [GradValue V]

omit [GradValue V] in
/-- Appending a node does not change the nodes stored at existing ids. -/
theorem getNode?_addNode_lt (t : Tape V) (nd : Tape.Node V) {id : Nat}
    (hid : id < t.nodes.size) : (t.addNode nd).1.getNode? id = t.getNode? id := by
  simp [Tape.getNode?, Tape.addNode, Array.getElem?_push_lt hid, Array.getElem?_eq_getElem hid]

/-- A successful accumulate keeps the size of the gradient array. -/
theorem addGradAll_size (t : Tape V) {grads grads' : Array V} {id : Nat} {g : V}
    (h : Tape.addGradAll (t := t) grads id g = .ok grads') : grads'.size = grads.size := by
  simp only [Tape.addGradAll, Pure.pure, Except.pure, Bind.bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals simp_all
  subst grads'
  simp

/-- A successful fold of accumulates keeps the size of the gradient array. -/
theorem foldlM_addGradAll_size (t : Tape V) :
    ∀ (cs : List (Nat × V)) (acc acc' : Array V),
      cs.foldlM (fun a (pid, pg) => Tape.addGradAll (t := t) a pid pg) acc = .ok acc' →
      acc'.size = acc.size
  | [], acc, acc', h => by cases h; rfl
  | (pid, pg) :: tl, acc, acc', h => by
      simp only [List.foldlM_cons] at h
      cases hret : Tape.addGradAll (t := t) acc pid pg with
      | error e => rw [hret] at h; cases h
      | ok acc1 =>
          rw [hret] at h
          exact (foldlM_addGradAll_size t tl acc1 acc' h).trans (addGradAll_size t hret)

/-- A successful step of the dense sweep keeps the size of the gradient array. -/
theorem backwardDenseFromStep_size (t : Tape V) {acc acc' : Array V} {id : Nat}
    (h : Tape.backwardDenseFromStep (t := t) acc id = .ok acc') : acc'.size = acc.size := by
  rw [Tape.backwardDenseFromStep_eq] at h
  simp only [Pure.pure, Except.pure, Bind.bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | cases h; rfl
    | cases h
    | exact foldlM_addGradAll_size t _ _ _ (by rw [← Array.foldlM_toList] at h; exact h)

/-- `addGradAll` at a node and a gradient slot that are both known, without the bounds match. -/
theorem addGradAll_of_getElem? (t : Tape V) (grads : Array V) (id : Nat) (g : V)
    {node : Tape.Node V} {ex : V} (hn : t.getNode? id = some node) (hg : grads[id]? = some ex) :
    Tape.addGradAll (t := t) grads id g =
      if node.requiresGrad = false then .ok grads
      else if h : GradValue.shape g = GradValue.shape node.value then
        (GradValue.check g node.value).bind fun _ =>
          if hex : GradValue.shape ex = GradValue.shape node.value then
            (GradValue.add (GradValue.retag ex node.value hex) (GradValue.retag g node.value h)).bind
              fun s => .ok (grads.setIfInBounds id s)
          else .error "autograd: gradient array has wrong shape for node"
      else .error "autograd: gradient contribution has wrong shape for parent" := by
  have hid : id < grads.size := (Array.getElem?_eq_some_iff.mp hg).1
  simp only [Tape.addGradAll, hn, Bind.bind, Pure.pure, Except.pure]
  split
  · rename_i hget
    simp [hg] at hget
  · rename_i existing hget
    have heq : existing = ex := Option.some.inj (hget.symm.trans hg)
    subst existing
    simp only [Except.bind]
    split
    · rfl
    · split
      · cases GradValue.check g node.value with
        | error e => rfl
        | ok u =>
          simp only
          split
          · have hset : ∀ v, grads.set id v hid = grads.setIfInBounds id v := by
              intro v
              simp [Array.setIfInBounds, hid]
            simp only [hset]
          · rfl
      · rfl

/-- `addGradAll` at an id of the prefix commutes with pushing an unused last slot. -/
theorem addGradAll_addNode_push' (t : Tape V) (nd : Tape.Node V) (v : V) (acc : Array V)
    (hacc : acc.size = t.nodes.size) (pid : Nat) (pg : V) (hpid : pid < t.nodes.size) :
    Tape.addGradAll (t := (t.addNode nd).1) (acc.push v) pid pg =
      Except.map (fun a => a.push v) (Tape.addGradAll (t := t) acc pid pg) := by
  have hpidAcc : pid < acc.size := by simpa [hacc] using hpid
  have hgetPrev : acc[pid]? = some (acc[pid]'hpidAcc) := Array.getElem?_eq_getElem hpidAcc
  have hgetNext : (acc.push v)[pid]? = some (acc[pid]'hpidAcc) := Array.getElem?_push_lt hpidAcc
  have hnode : t.getNode? pid = some (t.nodes[pid]'hpid) := by
    simp [Tape.getNode?, Array.getElem?_eq_getElem hpid]
  rw [addGradAll_of_getElem? _ _ _ _ ((getNode?_addNode_lt t nd hpid).trans hnode) hgetNext,
    addGradAll_of_getElem? _ _ _ _ hnode hgetPrev]
  split
  · rfl
  · split
    · cases GradValue.check pg (t.nodes[pid]'hpid).value with
      | error e => rfl
      | ok u =>
        simp only [Except.bind]
        split
        · cases GradValue.add (GradValue.retag acc[pid] (t.nodes[pid]'hpid).value ‹_›)
              (GradValue.retag pg (t.nodes[pid]'hpid).value ‹_›) with
          | error e => rfl
          | ok s =>
            simp only [Except.map]
            congr 1
            apply Array.ext'
            simp [Array.setIfInBounds, hpidAcc, Nat.lt_succ_of_lt hpidAcc, Array.set_push]
        · rfl
    · rfl

/-- A fold of accumulates into the prefix commutes with pushing an unused last slot. -/
theorem foldlM_addGradAll_addNode_push' (t : Tape V) (nd : Tape.Node V) (v : V) :
    ∀ (cs : List (Nat × V)) (acc : Array V), acc.size = t.nodes.size →
      (∀ {pid : Nat} {pg : V}, (pid, pg) ∈ cs → pid < t.nodes.size) →
      cs.foldlM (fun a (pid, pg) => Tape.addGradAll (t := (t.addNode nd).1) a pid pg)
          (acc.push v) =
        Except.map (fun a => a.push v)
          (cs.foldlM (fun a (pid, pg) => Tape.addGradAll (t := t) a pid pg) acc)
  | [], _, _, _ => rfl
  | (pid, pg) :: tl, acc, hacc, hpids => by
      have hhead := addGradAll_addNode_push' t nd v acc hacc pid pg (hpids (List.mem_cons_self ..))
      cases hret : Tape.addGradAll (t := t) acc pid pg with
      | error e =>
          rw [hret] at hhead
          simp only [Except.map] at hhead
          simp [List.foldlM, hret, hhead, Result.bind_error, Except.map]
      | ok acc1 =>
          rw [hret] at hhead
          simp only [Except.map] at hhead
          simp only [List.foldlM, hret, hhead, Result.bind_ok]
          exact foldlM_addGradAll_addNode_push' t nd v tl acc1
            ((addGradAll_size t hret).trans hacc) (fun hmem => hpids (List.mem_cons_of_mem _ hmem))

/-- A step of the dense sweep at a prefix id commutes with pushing an unused last slot. -/
theorem backwardDenseFromStep_addNode_push' (t : Tape V) (nd : Tape.Node V) (v : V) {id : Nat}
    (hid : id < t.nodes.size) (acc : Array V) (hacc : acc.size = t.nodes.size) :
    Tape.backwardDenseFromStep (t := (t.addNode nd).1) (acc.push v) id =
      Except.map (fun a => a.push v) (Tape.backwardDenseFromStep (t := t) acc id) := by
  have hidAcc : id < acc.size := by simpa [hacc] using hid
  have hgetAcc : acc[id]? = some (acc[id]'hidAcc) := Array.getElem?_eq_getElem hidAcc
  have hgetAccPush : (acc.push v)[id]? = some (acc[id]'hidAcc) := Array.getElem?_push_lt hidAcc
  simp only [Tape.backwardDenseFromStep_eq, getNode?_addNode_lt t nd hid, hgetAcc, hgetAccPush]
  cases t.getNode? id with
  | none => rfl
  | some node =>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    by_cases hreq : node.requiresGrad = false
    · simp [hreq, Except.map]
    · simp only [hreq]
      by_cases hshape : GradValue.shape acc[id] = GradValue.shape node.value
      · simp only [hshape, dite_true]
        cases GradValue.check acc[id] node.value with
        | error e => rfl
        | ok u =>
          dsimp only
          cases hback : node.contributions id (GradValue.retag acc[id] node.value hshape) with
          | error e => rfl
          | ok contribs =>
            have hfold := foldlM_addGradAll_addNode_push' t nd v contribs.toList acc hacc
              (fun hmem => Nat.lt_trans
                (Tape.Node.mem_contributions hback (by simpa using hmem)).1 hid)
            simp only [Array.foldlM_toList] at hfold
            exact hfold
      · simp [hshape, Except.map, throw, throwThe, MonadExceptOf.throw]

/-- The dense sweep over the prefix commutes with pushing an unused last slot. -/
theorem backwardDenseFromLoop_addNode_push' (t : Tape V) (nd : Tape.Node V) (v : V) :
    ∀ (m : Nat), m ≤ t.nodes.size → ∀ (acc : Array V), acc.size = t.nodes.size →
      Tape.backwardDenseFromLoop (t := (t.addNode nd).1) m (acc.push v) =
        Except.map (fun a => a.push v) (Tape.backwardDenseFromLoop (t := t) m acc)
  | 0, _, _, _ => rfl
  | m + 1, hm, acc, hacc => by
      have hmid : m < t.nodes.size := hm
      have hstep := backwardDenseFromStep_addNode_push' t nd v hmid acc hacc
      cases hret : Tape.backwardDenseFromStep (t := t) acc m with
      | error e =>
          rw [hret] at hstep
          simp only [Except.map] at hstep
          simp [Tape.backwardDenseFromLoop_succ, hret, hstep, Result.bind_error, Except.map]
      | ok acc1 =>
          rw [hret] at hstep
          simp only [Except.map] at hstep
          simp only [Tape.backwardDenseFromLoop_succ, hret, hstep, Result.bind_ok]
          exact backwardDenseFromLoop_addNode_push' t nd v m (Nat.le_of_lt hmid) acc1
            ((backwardDenseFromStep_size t hret).trans hacc)

end Push

/-! ## The recorded tape: values, erased contexts and the appended node -/

/-- A value of the recorded tape. -/
abbrev Val := Tape.Value ℝ
/-- The tape `Tape.apply` records. -/
abbrev VTape := Tape (Tape.Value ℝ)
/-- A node of the recorded tape. -/
abbrev VNode := Tape.Node (Tape.Value ℝ)

/-- A typed tensor as a value of the recorded tape. -/
def mkVal {s : Shape} (x : Tensor ℝ s) : Val := .tensor (mkAny x)

/-- A typed context as the gradient array of the recorded tape. -/
def eraseV {ss : List Shape} (w : TensorPack ℝ ss) : Array Val :=
  (TensorPack.erase w).map Tape.Value.tensor

@[simp] theorem size_eraseV {ss : List Shape} (w : TensorPack ℝ ss) :
    (eraseV w).size = ss.length := by
  simp [eraseV, TensorPack.size_erase]

theorem eraseV_snoc {ss : List Shape} {τ : Shape} (w : TensorPack ℝ ss) (y : Tensor ℝ τ) :
    eraseV (Pack.snoc w y) = (eraseV w).push (mkVal y) := by
  simp [eraseV, TensorPack.erase_snoc, mkVal, mkAny]

theorem eraseV_getElem? {ss : List Shape} (w : TensorPack ℝ ss) (i : Fin ss.length) :
    (eraseV w)[i.val]? = some (mkVal (Pack.get w i)) := by
  simp only [eraseV, Array.getElem?_map, toAnyArray_getElem?]
  rfl

/-- Retagging a tensor gradient against a tensor value of its own shape changes nothing. -/
theorem retag_mkVal {s : Shape} (g y : Tensor ℝ s)
    (h : GradValue.shape (mkVal g) = GradValue.shape (mkVal y)) :
    GradValue.retag (mkVal g) (mkVal y) h = mkVal g := by
  rfl

/-- The reverse step at a freshly appended node whose contributions fold to a context addition. -/
theorem backwardDenseFromStep_addNode {ss : List Shape} {τ : Shape}
    (t : VTape) (nd : VNode) (seedPrev contrib : TensorPack ℝ ss) (seedOut y : Tensor ℝ τ)
    (hsize : t.nodes.size = ss.length)
    (hreqNd : nd.requiresGrad = true) (hval : nd.value = mkVal y)
    {cs : Array (Nat × Val)}
    (hback : nd.contributions t.nodes.size (mkVal seedOut) = .ok cs)
    (hfold : cs.foldlM (fun acc2 (pid, pg) => Tape.addGradAll (t := t) acc2 pid pg)
        (eraseV seedPrev) = .ok (eraseV (TensorPack.add seedPrev contrib))) :
    Tape.backwardDenseFromStep (t := (t.addNode nd).1)
        ((eraseV seedPrev).push (mkVal seedOut)) t.nodes.size =
      .ok ((eraseV (TensorPack.add seedPrev contrib)).push (mkVal seedOut)) := by
  have hsizeArr : (eraseV seedPrev).size = t.nodes.size := by rw [size_eraseV, hsize]
  have hnodeLast : Tape.getNode? (t := (t.addNode nd).1) t.nodes.size = some nd := by
    simp [Tape.getNode?, Tape.addNode]
  have haccLast : ((eraseV seedPrev).push (mkVal seedOut))[t.nodes.size]?
      = some (mkVal seedOut) := by
    rw [← hsizeArr, Array.getElem?_push, ite_eq_left rfl]
  have hfoldLast :
      cs.foldlM (fun acc2 (pid, pg) => Tape.addGradAll (t := (t.addNode nd).1) acc2 pid pg)
        ((eraseV seedPrev).push (mkVal seedOut)) =
      .ok ((eraseV (TensorPack.add seedPrev contrib)).push (mkVal seedOut)) := by
    rw [← Array.foldlM_toList] at hfold ⊢
    rw [foldlM_addGradAll_addNode_push' t nd (mkVal seedOut) cs.toList _ hsizeArr
      (fun h => (Tape.Node.mem_contributions hback (by simpa using h)).1), hfold]
    rfl
  have hshape : GradValue.shape (mkVal seedOut) = GradValue.shape (mkVal y) := rfl
  rw [Tape.backwardDenseFromStep_eq]
  simp only [hnodeLast, haccLast, hreqNd, hval, Result.pure_eq_ok, Result.bind_ok,
    Bool.true_eq_false, ite_false, dite_eq_left hshape, retag_mkVal]
  show Bind.bind (m := Result) (Except.ok ()) _ = _
  rw [Result.bind_ok, hback, Result.bind_ok]
  exact hfoldLast

/-- **Inductive step of the eager link**, for any appended node whose contributions fold to the
    context addition of `vjp`. -/
theorem backwardDenseFrom_addNode {ss : List Shape} {τ : Shape}
    (t : VTape) (nd : VNode) (y : Tensor ℝ τ) (vjp : Tensor ℝ τ → TensorPack ℝ ss)
    (bp : TensorPack ℝ ss → TensorPack ℝ ss)
    (hsize : t.nodes.size = ss.length)
    (hreqNd : nd.requiresGrad = true) (hval : nd.value = mkVal y)
    (hbp : ∀ s : TensorPack ℝ ss,
      Tape.backwardDenseFrom (t := t) (eraseV s) = .ok (eraseV (bp s)))
    (hnd : ∀ (seedPrev : TensorPack ℝ ss) (seedOut : Tensor ℝ τ), ∃ cs,
      nd.contributions t.nodes.size (mkVal seedOut) = .ok cs ∧
      cs.foldlM (fun acc2 (pid, pg) => Tape.addGradAll (t := t) acc2 pid pg)
        (eraseV seedPrev) = .ok (eraseV (TensorPack.add seedPrev (vjp seedOut))))
    (seedPrev : TensorPack ℝ ss) (seedOut : Tensor ℝ τ) :
    Tape.backwardDenseFrom (t := (t.addNode nd).1) (eraseV (Pack.snoc seedPrev seedOut)) =
      .ok (eraseV (Pack.snoc (bp (TensorPack.add seedPrev (vjp seedOut))) seedOut)) := by
  obtain ⟨cs, hback, hfold⟩ := hnd seedPrev seedOut
  have hstepLast := backwardDenseFromStep_addNode t nd seedPrev (vjp seedOut) seedOut y hsize
    hreqNd hval hback hfold
  generalize TensorPack.add seedPrev (vjp seedOut) = seedPrev' at hstepLast ⊢
  have htNextSize : (t.addNode nd).1.nodes.size = t.nodes.size + 1 := by simp [Tape.addNode]
  have hsizeCheck : (eraseV (Pack.snoc seedPrev seedOut)).size = (t.addNode nd).1.nodes.size := by
    simp [htNextSize, hsize]
  have hsizePrev' : (eraseV seedPrev').size = t.nodes.size := by simp [hsize]
  have hloopPrev : Tape.backwardDenseFromLoop (t := t) t.nodes.size (eraseV seedPrev')
      = .ok (eraseV (bp seedPrev')) := by
    have h := hbp seedPrev'
    unfold Tape.backwardDenseFrom at h
    rwa [ite_eq_left hsizePrev'] at h
  have hloopFinal : Tape.backwardDenseFromLoop (t := (t.addNode nd).1) t.nodes.size
        ((eraseV seedPrev').push (mkVal seedOut)) =
      .ok ((eraseV (bp seedPrev')).push (mkVal seedOut)) := by
    rw [backwardDenseFromLoop_addNode_push' t nd (mkVal seedOut) t.nodes.size le_rfl _
      hsizePrev', hloopPrev]
    rfl
  unfold Tape.backwardDenseFrom
  rw [ite_eq_left hsizeCheck, htNextSize, eraseV_snoc,
    Tape.backwardDenseFromLoop_succ, hstepLast, Result.bind_ok, hloopFinal, eraseV_snoc]

/-! ## Leaves -/

/-- The tape `t` extended by one leaf per tensor of `x`, in order. -/
def addLeaves (t : VTape) : {Γ : List Shape} → TensorPack ℝ Γ → VTape
  | [], .nil => t
  | _ :: _, .cons x xs => addLeaves (CpuTape.leaf t x).1 xs

/-- `addLeaves` appends one leaf node per tensor of `x`. -/
theorem nodes_addLeaves (t : VTape) :
    {Γ : List Shape} → (x : TensorPack ℝ Γ) →
      (addLeaves t x).nodes = t.nodes ++ (eraseV x).map (fun v => Tape.Node.leaf v)
  | [], .nil => by simp [addLeaves, eraseV, TensorPack.erase]
  | _ :: Γ, .cons x xs => by
      simp [addLeaves, CpuTape.leaf, Tape.leaf, Tape.addNode,
        nodes_addLeaves (t := { nodes := t.nodes.push _ }) (x := xs), eraseV,
        TensorPack.erase_cons, Array.map_append, Array.append_singleton_assoc]

/-- The node at slot `i` of the leaves of `x`. -/
theorem getNode?_addLeaves_empty {Γ : List Shape} (x : TensorPack ℝ Γ) (i : Fin Γ.length) :
    (addLeaves (Tape.empty : VTape) x).getNode? i.val =
      some (Tape.Node.leaf (mkVal (Pack.get x i))) := by
  have hi : i.val < (eraseV x).size := by simp
  have hget : (eraseV x)[i.val] = mkVal (Pack.get x i) :=
    Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans (eraseV_getElem? x i))
  simp [Tape.getNode?, nodes_addLeaves, Tape.empty, hget]

/-- The dense sweep over the leaves of `x` leaves the gradient array unchanged. -/
theorem backwardDenseFromLoop_addLeaves_empty {Γ : List Shape} (x seed : TensorPack ℝ Γ) :
    ∀ n, n ≤ Γ.length →
      Tape.backwardDenseFromLoop (t := addLeaves (Tape.empty : VTape) x) n (eraseV seed) =
        .ok (eraseV seed)
  | 0, _ => rfl
  | n + 1, hn => by
      have hstep : Tape.backwardDenseFromStep (t := addLeaves (Tape.empty : VTape) x)
          (eraseV seed) n = .ok (eraseV seed) := by
        have hshape : GradValue.shape (mkVal (Pack.get seed ⟨n, hn⟩)) =
            GradValue.shape (mkVal (Pack.get x ⟨n, hn⟩)) := rfl
        rw [Tape.backwardDenseFromStep_eq]
        simp only [getNode?_addLeaves_empty x ⟨n, hn⟩, eraseV_getElem? seed ⟨n, hn⟩,
          Result.pure_eq_ok, Result.bind_ok, Tape.Node.leaf, Bool.true_eq_false, ite_false,
          dite_eq_left hshape]
        show Bind.bind (m := Result) (Except.ok ()) _ = _
        rw [Result.bind_ok]
        show Bind.bind (m := Result) ((Tape.Node.leaf _ none true).contributions n _) _ = _
        rw [Tape.Node.contributions_leaf, Result.bind_ok]
        rfl
      rw [Tape.backwardDenseFromLoop_succ, hstep, Result.bind_ok]
      exact backwardDenseFromLoop_addLeaves_empty x seed n (Nat.le_of_lt hn)

/-! ## The invariant of a recorded tape -/

/-- What the reverse-pass induction carries about a tape recording the context `ctx`. -/
structure TapeInv {ss : List Shape} (t : VTape) (ctx : TensorPack ℝ ss)
    (bp : TensorPack ℝ ss → TensorPack ℝ ss) : Prop where
  size : t.nodes.size = ss.length
  req : ∀ i (hi : i < t.nodes.size), (t.nodes[i]'hi).requiresGrad = true
  vals : t.nodes.map (fun n => n.value) = eraseV ctx
  bp_eq : ∀ s : TensorPack ℝ ss,
    Tape.backwardDenseFrom (t := t) (eraseV s) = .ok (eraseV (bp s))

/-- Appending a live node whose contributions fold to the context addition of `vjp` keeps the
    invariant, with the `snoc` reverse program. -/
theorem TapeInv.addNode {ss : List Shape} {τ : Shape} {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp)
    (nd : VNode) (y : Tensor ℝ τ) (vjp : Tensor ℝ τ → TensorPack ℝ ss)
    (hreqNd : nd.requiresGrad = true) (hval : nd.value = mkVal y)
    (hnd : ∀ (seedPrev : TensorPack ℝ ss) (seedOut : Tensor ℝ τ), ∃ cs,
      nd.contributions t.nodes.size (mkVal seedOut) = .ok cs ∧
      cs.foldlM (fun acc2 (pid, pg) => Tape.addGradAll (t := t) acc2 pid pg)
        (eraseV seedPrev) = .ok (eraseV (TensorPack.add seedPrev (vjp seedOut)))) :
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
  · simp [hnodes, h.vals, hval, eraseV_snoc]
  · intro s
    have hs : s = Pack.snoc (Pack.unsnoc s).1 (Pack.unsnoc s).2 := (Pack.snoc_unsnoc s).symm
    conv_lhs => rw [hs]
    exact backwardDenseFrom_addNode t nd y vjp bp h.size hreqNd hval h.bp_eq hnd _ _

/-- The leaves of `x` satisfy the invariant with the identity reverse program. -/
theorem tapeInv_leaves {Γ : List Shape} (x : TensorPack ℝ Γ) :
    TapeInv (addLeaves (Tape.empty : VTape) x) x id := by
  have hsize : (addLeaves (Tape.empty : VTape) x).nodes.size = Γ.length := by
    simp [nodes_addLeaves, Tape.empty]
  refine ⟨hsize, ?_, ?_, ?_⟩
  · intro i hi
    simp [nodes_addLeaves, Tape.empty, Tape.Node.leaf]
  · simp [nodes_addLeaves, Tape.empty, Tape.Node.leaf, Array.map_map, Function.comp_def]
  · intro s
    unfold Tape.backwardDenseFrom
    rw [ite_eq_left (by rw [size_eraseV, hsize]), hsize]
    exact backwardDenseFromLoop_addLeaves_empty x s Γ.length le_rfl

/-- Under the invariant, slot `idx` of the tape stores the context entry. -/
theorem TapeInv.getNode? {ss : List Shape} {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp) (i : Fin ss.length) :
    ∃ node : VNode, t.getNode? i.val = some node ∧ node.requiresGrad = true ∧
      node.value = mkVal (Pack.get ctx i) := by
  have hi : i.val < t.nodes.size := by rw [h.size]; exact i.isLt
  refine ⟨t.nodes[i.val], by simp [Tape.getNode?, hi], h.req _ hi, ?_⟩
  have hv := congrArg (fun a => a[i.val]?) h.vals
  simp only [Array.getElem?_map, eraseV_getElem?] at hv
  simpa [hi] using hv

/-- Under the invariant, a value port reads the context entry. -/
theorem TapeInv.requireValue {ss : List Shape} {s : Shape} {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp) (idx : Idx ss s) :
    Tape.requireValue (s := s) t idx.pos.val = .ok (TensorPack.getIdx ctx idx) := by
  obtain ⟨node, hn, -, hv⟩ := h.getNode? idx.pos
  obtain ⟨i, hi⟩ := idx
  subst hi
  simp [Tape.requireValue, Tape.getValue?, hn, hv, mkVal, mkAny, SomeTensor.ofTensor,
    SomeTensor.cast, TensorPack.getIdx]

/-- Under the invariant, every parent needs a gradient. -/
theorem TapeInv.flag {ss : List Shape} {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp) (i : Fin ss.length) :
    (t.getNode? i.val).any (·.requiresGrad) = true := by
  obtain ⟨node, hn, hr, -⟩ := h.getNode? i
  simp [hn, hr]

/-! ## One accumulate as a one-hot context addition -/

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
    ∀ {Γ' : List Shape} (w : TensorPack ℝ Γ'), TensorPack.add w (TensorPack.fill (0 : ℝ)) = w
  | [], .nil => rfl
  | s :: Γ', .cons x xs => by
      show Pack.cons (x + Tensor.full s (0 : ℝ)) (TensorPack.add xs (TensorPack.fill (0 : ℝ))) = _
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
              (TensorPack.add xs (TensorPack.fill (0 : ℝ))))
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

/-- **The sparse accumulate**: one `addGradAll` at slot `c` of an erased context performs the
    one-hot context addition, when the node at `c` is live and holds a tensor of the slot. -/
theorem addGradAll_erase_single {Γ' : List Shape} {s : Shape} (t : VTape)
    (c : Idx Γ' s) (u : Tensor ℝ s) (node : VNode) (y : Tensor ℝ (Γ'.get c.pos))
    (hn : t.getNode? c.pos.val = some node) (hrg : node.requiresGrad = true)
    (hv : node.value = mkVal y) (w : TensorPack ℝ Γ') :
    Tape.addGradAll (t := t) (eraseV w) c.pos.val (mkVal u)
      = .ok (eraseV (TensorPack.add w (TensorPack.single c u))) := by
  obtain ⟨i, h⟩ := c
  subst h
  have hlt : i.val < (TensorPack.erase w).size := by simp
  have hres : eraseV (TensorPack.add w (TensorPack.single ⟨i, rfl⟩ u))
      = (eraseV w).setIfInBounds i.val (mkVal (Pack.get w i + u)) := by
    apply Array.ext'
    simp [eraseV, toAnyList_add_single, mkVal, List.map_set]
  have hshape : GradValue.shape (mkVal u) = GradValue.shape (mkVal y) := rfl
  have hex : GradValue.shape (mkVal (Pack.get w i)) = GradValue.shape (mkVal y) := rfl
  rw [hres, addGradAll_of_getElem? t _ _ _ hn (eraseV_getElem? w i)]
  simp only [hrg, hv, Bool.true_eq_false, ite_false, dite_eq_left hshape, dite_eq_left hex,
    retag_mkVal]
  show (Except.ok () : Result Unit).bind _ = _
  simp [Except.bind, mkVal, mkAny, SomeTensor.add, SomeTensor.cast, SomeTensor.ofTensor,
    GradValue.add, Tape.Value.add]

/-- Under the invariant, one accumulate at `idx` is the one-hot context addition. -/
theorem TapeInv.addGradAll {ss : List Shape} {s : Shape} {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp) (idx : Idx ss s)
    (u : Tensor ℝ s) (w : TensorPack ℝ ss) :
    Tape.addGradAll (t := t) (eraseV w) idx.pos.val (mkVal u)
      = .ok (eraseV (TensorPack.add w (TensorPack.single idx u))) := by
  obtain ⟨node, hn, hr, hv⟩ := h.getNode? idx.pos
  exact addGradAll_erase_single t idx u node _ hn hr hv w

/-! ## One recorded operator -/

/-- **One recorded operator.** A successful `Tape.apply` of a one-output operator without an
    alias keeps the invariant, once its emitted contributions fold to the addition of `vjp`. -/
theorem TapeInv.apply {ss : List Shape} {τ : Shape} {ins : List Port} {t t' : VTape}
    {ctx : TensorPack ℝ ss} {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp)
    {name : String} {op : Op ins [⟨.value, τ⟩]} {args : Tape.Args (Tensor ℝ ·) ins}
    {o : Tape.Outs [⟨.value, τ⟩]} {rule : Op.Rule ℝ ins [⟨.value, τ⟩]} {xs : Port.Values ℝ ins}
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
        (eraseV seedPrev) = .ok (eraseV (TensorPack.add seedPrev (vjp seedOut)))) :
    TapeInv t' (Pack.snoc ctx (rule.forward xs).1)
      (fun seed => Pack.snoc
        (bp (TensorPack.add (Pack.unsnoc seed).1 (vjp (Pack.unsnoc seed).2)))
        (Pack.unsnoc seed).2) := by
  have hy : Tape.valueOutput? [⟨.value, τ⟩] (rule.forward xs)
      = some (mkAny (rule.forward xs).1) := rfl
  obtain ⟨-, -, ht⟩ := Tape.record_eq_ok (Tape.apply_eq_record hop hspec hxs)
  rw [Tape.prepared_value, hy] at ht
  have ht' : t' = (t.addNode (Tape.recordedNode name rule (Port.Args.refs id ins args)
      (Tape.Args.reads ins args).toArray (Tape.Args.flags t ins args)
      (Tape.prepared rule (Port.Args.refs id ins args) xs (Tape.Args.flags t ins args))
      (mkAny (rule.forward xs).1))).1 := ht
  subst ht'
  refine h.addNode _ _ vjp hflag rfl ?_
  intro sp so
  refine ⟨_, ?_, hfold sp so⟩
  have hsz : t.nodes.size = t.size := rfl
  rw [hsz, Tape.recordedNode_contributions hxs, Tape.prepared_of_aliasOf_eq_none halias]
  have hseed : Tape.seed (mkVal so) [⟨.value, τ⟩] = .ok (so, ()) := by
    simp [Tape.seed, Tape.seedAt, List.TProd.mapM, Tape.requireGrad, mkVal, mkAny,
      SomeTensor.ofTensor, SomeTensor.cast, bind, Except.bind, pure, Except.pure]
  simp only [rule.prepare_eq, hseed]
  rfl

/-- A rule without an alias rule never records an aliased node. -/
theorem aliasOf_eq_none {ins outs : List Port} {rule : Op.Rule ℝ ins outs}
    (h : rule.alias? = none) (ids : List (Option Nat)) : Tape.aliasOf rule ids = none := by
  simp [Tape.aliasOf, h]

open TypedGraph.GraphM in
/-- **A recorded unary operator** keeps the invariant with the `ofArm` node's VJP. -/
theorem TapeInv.unary {ss : List Shape} {σ τ : Shape} {t t' : VTape}
    {ctx : TensorPack ℝ ss} {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp)
    {name : String} {op : Op [⟨.value, σ⟩] [⟨.value, τ⟩]} {id' : Nat}
    (hr : (op.rule? (α := ℝ)).isSome = true) (idx : Idx ss σ)
    (hop : CpuTape.unary t name op idx.pos.val = .ok (t', id'))
    (halias : Tape.aliasOf ((op.rule? (α := ℝ)).get hr) [some idx.pos.val] = none)
    (horder : ((op.rule? (α := ℝ)).get hr).order = List.finRange 1) :
    TapeInv t'
      (Pack.snoc ctx ((((op.rule? (α := ℝ)).get hr).forward (TensorPack.getIdx ctx idx, ())).1))
      (fun seed => Pack.snoc
        (bp (TensorPack.add (Pack.unsnoc seed).1
          ((ResolvedArgs.emit (α := ℝ) (Frozen := Port.FrozenArg (Idx ss) (Unit → Tensor ℝ ·))
              (Data := fun β _ s => Unit → Tensor β s) (ins := [⟨.value, σ⟩]) (List.finRange 1)
            ((idx, ()) : ResolvedArgs ℝ Unit ss [⟨.value, σ⟩])
            (Port.Tangents.select [⟨.value, σ⟩] (Port.Flags.all [⟨.value, σ⟩])
              (((op.rule? (α := ℝ)).get hr).backward (TensorPack.getIdx ctx idx, ())
                ((Pack.unsnoc seed).2, ())))).dense ())))
        (Pack.unsnoc seed).2) := by
  have hspec : op.rule? (α := ℝ) = some ((op.rule? (α := ℝ)).get hr) := by simp
  have hxs : Tape.Args.read t [⟨.value, σ⟩] (idx.pos.val, ())
      = .ok (TensorPack.getIdx ctx idx, ()) := by
    show (do
      let x ← Tape.requireValue (s := σ) t idx.pos.val
      pure (x, ()) : Result (Port.Values ℝ [⟨.value, σ⟩])) = _
    rw [h.requireValue idx]
    rfl
  have hfl : Tape.Args.flags t [⟨.value, σ⟩] (idx.pos.val, ()) = (true, ()) := by
    show ((t.getNode? idx.pos.val).any (·.requiresGrad), ()) = _
    rw [h.flag idx.pos]
  simp only [CpuTape.unary, bind, Except.bind] at hop
  cases hap : Tape.apply t name op (idx.pos.val, ()) with
  | error e => rw [hap] at hop; cases hop
  | ok r =>
    obtain ⟨t'', o⟩ := r
    rw [hap] at hop
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, -⟩ := hop
    refine h.apply hap hspec hxs halias ?_
      (fun δ => (ResolvedArgs.emit (α := ℝ) (Frozen := Port.FrozenArg (Idx ss) (Unit → Tensor ℝ ·))
          (Data := fun β _ s => Unit → Tensor β s) (ins := [⟨.value, σ⟩]) (List.finRange 1)
        ((idx, ()) : ResolvedArgs ℝ Unit ss [⟨.value, σ⟩])
        (Port.Tangents.select [⟨.value, σ⟩] (Port.Flags.all [⟨.value, σ⟩])
          (((op.rule? (α := ℝ)).get hr).backward (TensorPack.getIdx ctx idx, ())
            (δ, ())))).dense ()) ?_
    · rw [hfl]
      rfl
    · intro sp so
      have hemit : ∀ gs : Port.Tangents ℝ [⟨.value, σ⟩],
          Tape.emit ((op.rule? (α := ℝ)).get hr)
            (Port.Args.refs id [⟨.value, σ⟩]
              ((idx.pos.val, ()) : Tape.Args (Tensor ℝ ·) [⟨.value, σ⟩]))
            (Port.Tangents.select [⟨.value, σ⟩]
              (Tape.Args.flags t [⟨.value, σ⟩] (idx.pos.val, ())) gs)
          = #[(idx.pos.val, mkVal gs.1)] := by
        rintro ⟨g, ⟨⟩⟩
        rw [hfl]
        simp only [Tape.emit, horder]
        rfl
      rw [hemit]
      simp only [List.foldlM_toArray, List.foldlM_cons, List.foldlM_nil, h.addGradAll,
        Result.bind_ok]
      refine congrArg (fun w => Except.ok (eraseV (TensorPack.add sp w))) ?_
      exact (Tape.Contributions.dense_single idx _).symm

open TypedGraph.GraphM in
/-- **A recorded binary operator** keeps the invariant with the `ofArm` node's VJP. -/
theorem TapeInv.binary {ss : List Shape} {σ₁ σ₂ τ : Shape} {t t' : VTape}
    {ctx : TensorPack ℝ ss} {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp)
    {name : String} {op : Op [⟨.value, σ₁⟩, ⟨.value, σ₂⟩] [⟨.value, τ⟩]} {id' : Nat}
    (hr : (op.rule? (α := ℝ)).isSome = true) (a : Idx ss σ₁) (b : Idx ss σ₂)
    (hop : CpuTape.binary t name op a.pos.val b.pos.val = .ok (t', id'))
    (halias : Tape.aliasOf ((op.rule? (α := ℝ)).get hr) [some a.pos.val, some b.pos.val] = none)
    (horder : ((op.rule? (α := ℝ)).get hr).order = List.finRange 2) :
    TapeInv t'
      (Pack.snoc ctx ((((op.rule? (α := ℝ)).get hr).forward
        (TensorPack.getIdx ctx a, TensorPack.getIdx ctx b, ())).1))
      (fun seed => Pack.snoc
        (bp (TensorPack.add (Pack.unsnoc seed).1
          ((ResolvedArgs.emit (α := ℝ) (Frozen := Port.FrozenArg (Idx ss) (Unit → Tensor ℝ ·))
              (Data := fun β _ s => Unit → Tensor β s) (ins := [⟨.value, σ₁⟩, ⟨.value, σ₂⟩])
              (List.finRange 2)
            ((a, b, ()) : ResolvedArgs ℝ Unit ss [⟨.value, σ₁⟩, ⟨.value, σ₂⟩])
            (Port.Tangents.select [⟨.value, σ₁⟩, ⟨.value, σ₂⟩]
              (Port.Flags.all [⟨.value, σ₁⟩, ⟨.value, σ₂⟩])
              (((op.rule? (α := ℝ)).get hr).backward
                (TensorPack.getIdx ctx a, TensorPack.getIdx ctx b, ())
                ((Pack.unsnoc seed).2, ())))).dense ())))
        (Pack.unsnoc seed).2) := by
  have hspec : op.rule? (α := ℝ) = some ((op.rule? (α := ℝ)).get hr) := by simp
  have hxs : Tape.Args.read t [⟨.value, σ₁⟩, ⟨.value, σ₂⟩] (a.pos.val, b.pos.val, ())
      = .ok (TensorPack.getIdx ctx a, TensorPack.getIdx ctx b, ()) := by
    show (do
      let x ← Tape.requireValue (s := σ₁) t a.pos.val
      pure (x, ← (do
        let y ← Tape.requireValue (s := σ₂) t b.pos.val
        pure (y, ()) : Result (Port.Values ℝ [⟨.value, σ₂⟩]))) :
        Result (Port.Values ℝ [⟨.value, σ₁⟩, ⟨.value, σ₂⟩])) = _
    rw [h.requireValue a, h.requireValue b]
    rfl
  have hfl : Tape.Args.flags t [⟨.value, σ₁⟩, ⟨.value, σ₂⟩] (a.pos.val, b.pos.val, ())
      = (true, true, ()) := by
    show ((t.getNode? a.pos.val).any (·.requiresGrad),
      (t.getNode? b.pos.val).any (·.requiresGrad), ()) = _
    rw [h.flag a.pos, h.flag b.pos]
  simp only [CpuTape.binary, bind, Except.bind] at hop
  cases hap : Tape.apply t name op (a.pos.val, b.pos.val, ()) with
  | error e => rw [hap] at hop; cases hop
  | ok r =>
    obtain ⟨t'', o⟩ := r
    rw [hap] at hop
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, -⟩ := hop
    refine h.apply hap hspec hxs halias ?_
      (fun δ => (ResolvedArgs.emit (α := ℝ) (Frozen := Port.FrozenArg (Idx ss) (Unit → Tensor ℝ ·))
          (Data := fun β _ s => Unit → Tensor β s) (ins := [⟨.value, σ₁⟩, ⟨.value, σ₂⟩])
          (List.finRange 2)
        ((a, b, ()) : ResolvedArgs ℝ Unit ss [⟨.value, σ₁⟩, ⟨.value, σ₂⟩])
        (Port.Tangents.select [⟨.value, σ₁⟩, ⟨.value, σ₂⟩]
          (Port.Flags.all [⟨.value, σ₁⟩, ⟨.value, σ₂⟩])
          (((op.rule? (α := ℝ)).get hr).backward
            (TensorPack.getIdx ctx a, TensorPack.getIdx ctx b, ()) (δ, ())))).dense ()) ?_
    · rw [hfl]
      rfl
    · intro sp so
      have hemit : ∀ gs : Port.Tangents ℝ [⟨.value, σ₁⟩, ⟨.value, σ₂⟩],
          Tape.emit ((op.rule? (α := ℝ)).get hr)
            (Port.Args.refs id [⟨.value, σ₁⟩, ⟨.value, σ₂⟩]
              ((a.pos.val, b.pos.val, ()) :
                Tape.Args (Tensor ℝ ·) [⟨.value, σ₁⟩, ⟨.value, σ₂⟩]))
            (Port.Tangents.select [⟨.value, σ₁⟩, ⟨.value, σ₂⟩]
              (Tape.Args.flags t [⟨.value, σ₁⟩, ⟨.value, σ₂⟩] (a.pos.val, b.pos.val, ())) gs)
          = #[(a.pos.val, mkVal gs.1), (b.pos.val, mkVal gs.2.1)] := by
        rintro ⟨ga, gb, ⟨⟩⟩
        rw [hfl]
        simp only [Tape.emit, horder]
        rfl
      rw [hemit]
      simp only [List.foldlM_toArray, List.foldlM_cons, List.foldlM_nil, h.addGradAll,
        Result.bind_ok]
      refine congrArg (fun w => Except.ok (eraseV w)) ?_
      rw [tensorPack_add_assoc]
      refine congrArg (TensorPack.add sp) ?_
      exact ((Tape.Contributions.dense_add _ _).trans (congrArg₂ TensorPack.add
        (Tape.Contributions.dense_single a _) (Tape.Contributions.dense_single b _))).symm

/-! ## Provenance and the endpoints -/

open TypedGraph.GraphM in
/-- **Provenance**: `t` was recorded with `Tape.apply`, one node per graph node, from the leaves
    of `x`. Each recorded operator has no alias at its parents and emits in port order. -/
inductive EagerBuilds {Γ : List Shape} :
    {ss : SnocList Shape} → PGraph Γ ss → TensorPack ℝ Γ → VTape → Prop
  | nil (x : TensorPack ℝ Γ) :
      EagerBuilds .nil x (addLeaves (Tape.empty : VTape) x)
  | unary {ss : SnocList Shape} {σ τ : Shape} {g : PGraph Γ ss} {x : TensorPack ℝ Γ}
      {t t' : VTape} {id : Nat} {name : String} {op : Op [⟨.value, σ⟩] [⟨.value, τ⟩]}
      (hr : (op.rule? (α := ℝ)).isSome = true) (idx : Idx (Γ ++ ss) σ)
      {jvp : Port.Values ℝ [⟨.value, σ⟩] → Port.Tangents ℝ [⟨.value, σ⟩] → Tensor ℝ τ}
      (adj : ∀ xs dxs (δ : Tensor ℝ τ), Tensor.dotProduct (jvp xs dxs) δ =
        Port.Tangents.dot [⟨.value, σ⟩] dxs
          (((op.rule? (α := ℝ)).get hr).backward xs (δ, ())))
      (hg : EagerBuilds g x t)
      (hop : CpuTape.unary t name op idx.pos.val = .ok (t', id))
      (halias : Tape.aliasOf ((op.rule? (α := ℝ)).get hr) [some idx.pos.val] = none)
      (horder : ((op.rule? (α := ℝ)).get hr).order = List.finRange 1) :
      EagerBuilds (.snoc g (Tape.LawfulNode.ofArm op hr
        ((idx, ()) : ResolvedArgs ℝ Unit (Γ ++ ss) [⟨.value, σ⟩]) adj)) x t'
  | binary {ss : SnocList Shape} {σ₁ σ₂ τ : Shape} {g : PGraph Γ ss} {x : TensorPack ℝ Γ}
      {t t' : VTape} {id : Nat} {name : String}
      {op : Op [⟨.value, σ₁⟩, ⟨.value, σ₂⟩] [⟨.value, τ⟩]}
      (hr : (op.rule? (α := ℝ)).isSome = true) (a : Idx (Γ ++ ss) σ₁) (b : Idx (Γ ++ ss) σ₂)
      {jvp : Port.Values ℝ [⟨.value, σ₁⟩, ⟨.value, σ₂⟩] →
        Port.Tangents ℝ [⟨.value, σ₁⟩, ⟨.value, σ₂⟩] → Tensor ℝ τ}
      (adj : ∀ xs dxs (δ : Tensor ℝ τ), Tensor.dotProduct (jvp xs dxs) δ =
        Port.Tangents.dot [⟨.value, σ₁⟩, ⟨.value, σ₂⟩] dxs
          (((op.rule? (α := ℝ)).get hr).backward xs (δ, ())))
      (hg : EagerBuilds g x t)
      (hop : CpuTape.binary t name op a.pos.val b.pos.val = .ok (t', id))
      (halias : Tape.aliasOf ((op.rule? (α := ℝ)).get hr) [some a.pos.val, some b.pos.val] = none)
      (horder : ((op.rule? (α := ℝ)).get hr).order = List.finRange 2) :
      EagerBuilds (.snoc g (Tape.LawfulNode.ofArm op hr
        ((a, b, ()) : ResolvedArgs ℝ Unit (Γ ++ ss) [⟨.value, σ₁⟩, ⟨.value, σ₂⟩]) adj)) x t'

/-- The invariant transported along an equation of shape lists. -/
theorem TapeInv.cast {ss ss' : List Shape} (e : ss = ss') {t : VTape} {ctx : TensorPack ℝ ss}
    {bp : TensorPack ℝ ss → TensorPack ℝ ss} (h : TapeInv t ctx bp) :
    TapeInv t (Pack.cast e ctx) (fun s => Pack.cast e (bp (Pack.cast e.symm s))) := by
  subst e
  simpa using h

/-- An eagerly recorded tape satisfies the invariant of its graph. -/
theorem EagerBuilds.inv {Γ : List Shape} : ∀ {ss : SnocList Shape} {g : PGraph Γ ss}
    {x : TensorPack ℝ Γ} {t : VTape}, EagerBuilds g x t →
    TapeInv t (g.toData.eval x ()) (g.toData.backpropAllCtx x ()) := by
  intro ss g x t hb
  induction hb with
  | nil x =>
    have h := (tapeInv_leaves x).cast (List.append_nil Γ).symm
    have hbp : (fun s : TensorPack ℝ (Γ ++ []) =>
        Pack.cast (List.append_nil Γ).symm (id (Pack.cast (List.append_nil Γ).symm.symm s))) =
        fun s => s := by
      funext s
      simp
    rw [hbp] at h
    exact h
  | unary hr idx adj hg hop halias horder ih =>
    exact (ih.unary hr idx hop halias horder).cast (SnocList.append_toList_snoc _ _ _)
  | binary hr a b adj hg hop halias horder ih =>
    exact (ih.binary hr a b hop halias horder).cast (SnocList.append_toList_snoc _ _ _)

/-- On an eagerly recorded tape the dense reverse pass is the graph's reverse program. -/
theorem backwardDenseFrom_eager {Γ : List Shape} {ss : SnocList Shape} {g : PGraph Γ ss}
    {x : TensorPack ℝ Γ} {t : VTape} (hb : EagerBuilds g x t) (seed : TensorPack ℝ (Γ ++ ss)) :
    Tape.backwardDenseFrom (t := t) (eraseV seed) =
      .ok (eraseV (g.toData.backpropAllCtx x () seed)) :=
  hb.inv.bp_eq seed

/-- An eagerly recorded tape forward-simulates its graph: it stores, slot by slot, the values of
    `evalVec` as tensors. -/
theorem forwardSim_eager {Γ : List Shape} {ss : SnocList Shape} {g : PGraph Γ ss}
    {x : TensorPack ℝ Γ} {t : VTape} (hb : EagerBuilds g x t) :
    t.nodes.size = (Γ ++ ss).length ∧
      ∀ i : Fin (Γ ++ ss).length,
        t.getValue? i.val = some (.tensor (ctxSlotValue g (TensorPack.toVec x) i)) := by
  refine ⟨hb.inv.size, ?_⟩
  intro i
  obtain ⟨node, hn, -, hv⟩ := hb.inv.getNode? i
  simp only [Tape.getValue?, hn, Option.map_some, hv, ctxSlotValue, mkVal]
  rw [GraphData.evalVec_flattenCtx, CtxVec.getBlock_toVec, Tensor.ofVec_toVec]

/-- The tensors of an erased context are the context erased to tensors. -/
theorem eraseV_map_toSomeTensor {ss : List Shape} (w : TensorPack ℝ ss) :
    (eraseV w).map Tape.Value.toSomeTensor = TensorPack.erase w := by
  simp [eraseV, Array.map_map, Function.comp_def, Tape.Value.toSomeTensor]

/-- **Pointwise eager endpoint**: on an eagerly recorded tape the dense reverse pass succeeds and
    the tensors of its `Γ`-prefix realise `(fderiv ℝ evalVec x)† seed`. -/
theorem direct_PR_soundness_eager_at {Γ : List Shape} {ss : SnocList Shape}
    (g : PGraph Γ ss) (x : TensorPack ℝ Γ)
    (hg : GraphData.FDerivCorrectAt (Γ := Γ) g.toData () (TensorPack.toVec x))
    {t : VTape} (hb : EagerBuilds g x t) (seed : TensorPack ℝ (Γ ++ ss)) :
    ∃ out : Array Val,
      Tape.backwardDenseFrom (t := t) (grads0 := eraseV seed) = .ok out ∧
      ArrCorr ((fderiv ℝ (g.toData.evalVec ()) (TensorPack.toVec x)).adjoint
          (TensorPack.toVec seed))
        ((out.map Tape.Value.toSomeTensor).extract 0 Γ.length) := by
  obtain ⟨-, h2⟩ := Tape.Graph.backwardDenseFrom_eq_fderiv g x () seed hg
  refine ⟨_, backwardDenseFrom_eager hb seed, ?_⟩
  rw [eraseV_map_toSomeTensor, toAnyArray_extract_takeLeft, ← h2]
  exact arrCorr_toVec _

/-- **The eager endpoint** for an everywhere-differentiable graph. -/
theorem direct_PR_soundness_eager {Γ : List Shape} {ss : SnocList Shape}
    (g : PGraph Γ ss) (hg : GraphData.FDerivCorrect (Γ := Γ) g.toData ())
    (x : TensorPack ℝ Γ) {t : VTape} (hb : EagerBuilds g x t)
    (seed : TensorPack ℝ (Γ ++ ss)) :
    ∃ out : Array Val,
      Tape.backwardDenseFrom (t := t) (grads0 := eraseV seed) = .ok out ∧
      ArrCorr ((fderiv ℝ (g.toData.evalVec ()) (TensorPack.toVec x)).adjoint
          (TensorPack.toVec seed))
        ((out.map Tape.Value.toSomeTensor).extract 0 Γ.length) :=
  direct_PR_soundness_eager_at g x (hg.at _) hb seed

end PRSim
