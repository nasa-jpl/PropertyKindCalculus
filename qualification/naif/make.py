from syntax48 import *
out=Path('out')
out.mkdir(exist_ok=True)
T=dict(zip('coordinate-system-rotation coordinate-axis rotation-angle counterclockwise-rotation angle angle-unit rotation-matrix right-handed-basis matrix rotation euler-angle spice-quaternion engineering-quaternion quaternion quaternion-style scalar-part vector-part unit-quaternion reference-frame frame-name frame-id-code frame-class frame-origin inertial-frame fixed-offset-frame relative-frame frame-definition'.split(),
['Turn','Fin 3','Rat','{x : Rat // x > 0}','Rat × Units','Units','RotationMatrix R','{x : RotationMatrix R // handed x}','Fin 3 → Fin 3 → R','RotationMatrix R','Slot','SpiceQuaternion R','EngineeringQuaternion R','Both R','Bool','R','R × R × R','{x : Both R // Sum.elim SpiceQuaternion.normSq EngineeringQuaternion.normSq x = 1}','Ref','String','Int','Nat','Int','{k : Kind // k = Kind.inertial}','Fixed R','Ref','Spec R'],strict=True))
def v(x):return "v"+x.replace("-","_")
def atomlean(k,xs):
    a,b,c=([v(x) for x in xs]+['',''])[:3]
    s=stem(xs[0])
    m=a+'.entry' if s=='rotation-matrix' else a
    vals={
    '(coordinate-system-rotation)(isAbout)(coordinate-axis)':f'{b} = {a}.1',
    '(coordinate-system-rotation)(isBy)(rotation-angle)':f'{b} = {a}.2',
    'is:vector-rotation':f'({a}, Motion.axes).2 = Motion.vector',
    'hasPositiveMeasure':f'{a}.val > 0',
    'isMeasuredIn':f'{b} = {a}.2' if s=='angle' else f'({a}, Units.radians).2 = Units.radians',
    'is:orthogonal-matrix':f'orth {a}.entry',
    'hasDeterminantOne':f'RotationMatrix.det {a}.entry = 1',
    'hasColumnsThatForm':f'{b}.val = {a}',
    'isTransposeOf':f'{a} = (fun i j => {b}.entry j i)',
    'is:rotation-matrix':f'∃ r : RotationMatrix R, {a} = r.entry',
    'isMatrixProductOf':f'{m} = RotationMatrix.product {b}.entry {c}.entry',
    'isCompositionOf':f'{a}.act = {b}.act ∘ {c}.act',
    '(rotation-matrix)(represents)(rotation)':f'{a}.act = {b}.act',
    'eulerAngleIsAbout':f'{b} = {a}.2.1',
    'isOfStyle':{'spice-quaternion':f'style (R := R) (.inl {a}) = true','engineering-quaternion':f'style (R := R) (.inr {a}) = false','quaternion':f'{b} = style {a}'}.get(s),
    'is:engineering-quaternion':f'∃ q : EngineeringQuaternion R, (Sum.inl {a} : Both R) = Sum.inr q',
    '(scalar-part)(isPartOf)(quaternion)':f'{b} = scalar {a}',
    '(vector-part)(isPartOf)(quaternion)':f'{b} = vector {a}',
    'hasUnitLength':f'Sum.elim SpiceQuaternion.normSq EngineeringQuaternion.normSq {a}.val = 1' if s=='unit-quaternion' else f'{a}.normSq = 1',
    'representsMatrix':{'spice-quaternion':f'{a}.Represents {b}','quaternion':f'denotes {b} {a}','engineering-quaternion':f'∃ h, {a}.toMatrix h = {b}'}.get(s),
    'isNegativeOf':f'{a} = negative {b}',
    '(engineering-quaternion)(isEquivalentTo)(spice-quaternion)':f'{b} = {a}.toSpice',
    'isQuaternionProductOf':f'{a} = {b}.mul {c}',
    'isConjugateOf':f'{a} = conj {b}',
    'representsRotation':f'{a}.RepresentsRotation {b}.act',
    'hasFrameName':f'{b} = {a}.1','hasFrameIdCode':f'{b} = {a}.2.1','hasFrameClass':f'{b} = {a}.2.2.1',
    '(frame-origin)(isPartOf)(reference-frame)':f'{b} = {a}.2.2.2',
    'is:fixed-offset-frame':f'{a}.val = Kind.fixed',
    '(fixed-offset-frame)(isOffsetFrom)(relative-frame)':f'{b} = {a}.1',
    'hasFrameDefinition':f'{b} = {a}.2.1','convertsVectors':f'{c} = {b}.1 ∧ {a} = {b}.2.2',
    'statesMatrix':f'sm {a} {b}','statesQuaternion':f'sq {a} {b}','statesEulerAngle':f'se {a} {b}',
    '(reference-frame)(isARealizationOf)(reference-system)':'system Realization.ICRF = System.ICRS'}
    assert vals[k]
    return '('+vals[k]+')'
def lean(t):
    o,*a=t
    if o=='atom':return atomlean(a[0],a[1:])
    if o=='not':return '(¬ '+lean(a[0])+')'
    if o in ['or','and','implies']:return '('+lean(a[0])+{'or':' ∨ ','and':' ∧ ','implies':' → '}[o]+lean(a[1])+')'
    x,b=a
    h=f'{v(x)} : {T[stem(x)]}'
    if o in ['each','some']:return '('+('∀ ' if o=='each' else '∃ ')+h+', '+lean(b)+')'
    return '('+{'exactly one':'one','at most one':'lone','exactly 2':'two','exactly 3':'three'}[o]+' (fun '+h+' => '+lean(b)+'))'
proofs={
 1:'exact fun t => field t.1',2:'exact fun t => field t.2',3:'intro _ h; cases h',
 4:'exact fun t => t.property',5:'exact fun a => field a.2',6:'exact fun _ _ _ => rfl',
 7:'exact fun m => m.orthogonal',8:'exact fun m => m.det_one',
 9:'exact fun m => ⟨⟨m, m.right_handed⟩,rfl⟩',10:'exact fun _ m h => ⟨m.transpose,h⟩',
 11:'exact fun _ m n h => ⟨m.comp n,h⟩',12:'exact RotationMatrix.unique_composition',
 13:'exact fun m => ⟨m,rfl⟩',14:'exact fun e => field e.2.1',15:'exact fun _ => rfl',16:'exact fun _ => rfl',
 17:'exact fun _ _ _ h k => h.trans k.symm',18:'rintro _ ⟨_,h⟩; cases h',
 19:'exact fun x => field (scalar x)',20:'exact fun x => field (vector x)',21:'exact fun x => x.property',
 22:'exact fun _ _ h => h.unit',23:'exact fun _ h => SpiceQuaternion.unique_matrix h',
 24:'''rintro _ p m ⟨rfl,h⟩
  cases p with
  | inl s => exact SpiceQuaternion.Represents.neg h
  | inr e =>
    change ∃ u, e.toMatrix u = m at h
    obtain ⟨u,rfl⟩ := h
    exact e.neg_same_matrix u''',
 25:'exact fun q => field q.toSpice',
 26:'rintro p _ _ ⟨rfl,u,rfl⟩; exact p.represents_toMatrix u',
 27:'''rintro _ p q a b c ⟨⟨⟨rfl,h⟩,k⟩,e⟩
  have eq : a = b.comp c := RotationMatrix.ext e
  rw [eq]
  exact h.mul k''',
 28:'exact fun q => field (conj q)',
 29:'''intro m
  obtain ⟨p,h,t⟩ := SpiceQuaternion.rotation_has_two_quaternions m
  exact ⟨p,-p,h,t⟩''',
 30:'exact fun _ _ h => h.unit',
 31:'''intro p h
  obtain ⟨m,a,u⟩ := SpiceQuaternion.unique_matrix h
  exact ⟨m,⟨m,a,rfl⟩,fun _ k => u _ k.matrix⟩''',
 32:'''rintro p a b ⟨h,e⟩
  rw [← e] at h
  exact h.matrix''',
 33:'''rintro _ p q a b c ⟨⟨⟨rfl,h⟩,k⟩,e⟩
  rw [e]
  exact h.mul k''',
 34:'exact fun x => field x.1',35:'exact fun x => field x.2.1',36:'exact fun x => field x.2.2.1',
 37:'exact fun x => field x.2.2.2',38:'rintro ⟨_,rfl⟩ h; cases h',
 39:'exact fun x => field x.1',40:'exact fun x => field x.2.1',
 41:'exact fun x _ h => ⟨x.2.2,⟨h,rfl⟩,fun _ p => p.2⟩',
 42:'''intro x
  cases x with
  | matrix m => exact .inl (.inl (field m))
  | quat p _ => exact .inl (.inr (field p))
  | angles a => exact .inr ⟨(0,a 0),rfl⟩''',
 43:'intro x; cases x <;> simp [sm,sq]',44:'intro x; cases x <;> simp [sm,se]',
 45:'intro x; cases x <;> simp [sq,se]',
 46:'''intro x
  cases x with
  | matrix _ => simp [se]
  | quat _ _ => simp [se]
  | angles a =>
    intro _
    refine ⟨(0,a 0),(1,a 1),(2,a 2),?_,?_,?_,?_⟩
    · simp
    · simp
    · simp
    · rintro ⟨i,t⟩
      match i with
      | 0 | 1 | 2 => simp [se]''',
 47:'''intro x p
  cases x with
  | matrix _ => simp [sq]
  | angles _ => simp [sq]
  | quat q h => simp [sq]; rintro rfl; exact h''',
 48:'rfl'}
def build():
    src=Path('model.txt').read_text()
    real="""import PropertyKindCalculus.QuaternionReal
open PropertyKindCalculus
namespace Stage
def two {α : Type} (p : α → Prop) := ∃ a b, a ≠ b ∧ ∀ x, p x ↔ x = a ∨ x = b
"""
    for i,t in enumerate(trees,1):
        statement=lean(t)
        part=f"\n-- {rules[i-1]['id']}\ntheorem rule{i} : {statement} := by\n  {proofs[i]}\n#print axioms rule{i}\n"
        if i==29:real+=re.sub(r'\bR\b','ℝ',part)
        else:src+=part
    (out/'Contracts.lean').write_text(src+'end Stage\n')
    (out/'RealCase.lean').write_text(real+'end Stage\n')
if __name__=='__main__':build()
