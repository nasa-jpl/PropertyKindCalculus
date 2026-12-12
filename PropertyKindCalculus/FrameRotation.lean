/-
# FrameRotation — the elementary turns of a three-dimensional frame

A turn about a coordinate axis, as a `FrameChange 3 R f g` built from the cosine and the sine
of its angle. The carrier is arbitrary and no trigonometry is evaluated here, so the same
definition runs at `Float` (the caller supplies `Float.cos` and `Float.sin`) and is reasoned
about at `ℝ`, or over any commutative ring, where the caller supplies `c * c + s * s = 1`
(`FrameLaws.aboutThird_isOrthonormal`, `FrameLaws.aboutFirst_isOrthonormal`).

Two axes are enough for the classical orbital elements: the change from the orbit plane's
frame to the reference frame is a turn about the third axis by `ω`, about the first by `i`,
and about the third by `Ω`.
-/

module

public import PropertyKindCalculus.Frame

@[expose] public section Interface

namespace PropertyKindCalculus

namespace FrameChange

variable {R : Type} [Zero R] [One R] [Neg R]
variable {f g h : Frame}

/-- A turn about the third axis, from the cosine `c` and the sine `s` of its angle:
`[[c, −s, 0], [s, c, 0], [0, 0, 1]]`. -/
def aboutThird (f g : Frame) (c s : R) : FrameChange 3 R f g :=
  ⟨fun i j => match i.val, j.val with
    | 0, 0 => c | 0, 1 => -s
    | 1, 0 => s | 1, 1 => c
    | 2, 2 => 1
    | _, _ => 0⟩

/-- A turn about the first axis, from the cosine `c` and the sine `s` of its angle:
`[[1, 0, 0], [0, c, −s], [0, s, c]]`. -/
def aboutFirst (f g : Frame) (c s : R) : FrameChange 3 R f g :=
  ⟨fun i j => match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => c | 1, 2 => -s
    | 2, 1 => s | 2, 2 => c
    | _, _ => 0⟩

/-- **Third axis, first axis, third axis**: the turn by `ω` about the third axis, then by `i`
about the first, then by `Ω` about the third, as one matrix from `f` to `g`. The frames `a`
and `b` reached after the first and the second turn are named, so each turn keeps its type. -/
def thirdFirstThird [Add R] [Mul R] (f a b g : Frame) (cΩ sΩ ci si cω sω : R) :
    FrameChange 3 R f g :=
  (aboutThird b g cΩ sΩ).comp ((aboutFirst a b ci si).comp (aboutThird f a cω sω))

end FrameChange

end PropertyKindCalculus

end Interface
