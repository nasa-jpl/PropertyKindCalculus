/-
# R20 — fixed rotations, NAIF packages A and C

The note is the exact rule id in requirements/naif/domains. Named fields
and distinct structure types specify the part and style constraints.
The engineering product is derived, so it has no NAIF requirement tag.
-/
module

public import PropertyKindCalculus.QuaternionReal
meta import PropertyKindCalculus.QuaternionReal
public import PropertyKindCalculus.Requirements.Attributes
meta import PropertyKindCalculus.Requirements.Attributes

@[expose] public section Blanket

namespace PropertyKindCalculus

/-! ## A. Rotation matrices -/

attribute [requirement "R20" specifies "rotation-matrix-is-orthogonal"]
  RotationMatrix.orthogonal
attribute [requirement "R20" specifies "rotation-matrix-has-determinant-one"]
  RotationMatrix.det_one
attribute [requirement "R20" proves "rotation-matrix-is-right-handed"]
  RotationMatrix.right_handed
attribute [requirement "R20" specifies "transpose-of-rotation-matrix"]
  RotationMatrix.transpose
attribute [requirement "R20" specifies "product-of-rotation-matrices"]
  RotationMatrix.comp
attribute [requirement "R20" proves "two-rotations-have-one-composition"]
  RotationMatrix.unique_composition
attribute [requirement "R20" specifies "rotation-matrix-represents-a-rotation"]
  RotationMatrix.act

/-! ## C. Quaternions -/

attribute [requirement "R20" specifies "spice-quaternion-is-of-spice-style"]
  SpiceQuaternion
attribute [requirement "R20" specifies "engineering-quaternion-is-of-engineering-style"]
  EngineeringQuaternion
attribute [requirement "R20" specifies "one-style-per-quaternion"]
  SpiceQuaternion EngineeringQuaternion
attribute [requirement "R20" specifies "spice-quaternion-is-not-engineering-quaternion"]
  SpiceQuaternion EngineeringQuaternion
attribute [requirement "R20" specifies "quaternion-has-one-scalar-part"]
  SpiceQuaternion.scalar EngineeringQuaternion.scalar
attribute [requirement "R20" specifies "quaternion-has-one-vector-part"]
  SpiceQuaternion EngineeringQuaternion
attribute [requirement "R20" specifies "unit-quaternion-has-unit-length"]
  SpiceQuaternion.normSq EngineeringQuaternion.normSq
attribute [requirement "R20" proves "representing-spice-quaternion-has-unit-length"]
  SpiceQuaternion.Represents.unit
attribute [requirement "R20" proves "unit-spice-quaternion-represents-one-matrix"]
  SpiceQuaternion.unique_matrix
attribute [requirement "R20" proves "negative-represents-the-same-matrix"]
  SpiceQuaternion.Represents.neg EngineeringQuaternion.neg_same_matrix
attribute [requirement "R20" specifies "engineering-quaternion-has-one-equivalent"]
  EngineeringQuaternion.toSpice
attribute [requirement "R20" proves "equivalent-quaternions-represent-the-same-matrix"]
  EngineeringQuaternion.represents_toMatrix
attribute [requirement "R20" proves "quaternion-product-represents-matrix-product"]
  SpiceQuaternion.Represents.mul
attribute [requirement "R20" specifies "quaternion-has-one-conjugate"]
  SpiceQuaternion.conj EngineeringQuaternion.conj
attribute [requirement "R20" proves "rotation-has-two-quaternions"]
  SpiceQuaternion.rotation_has_two_quaternions
attribute [requirement "R20" proves "quaternion-of-rotation-has-unit-length"]
  SpiceQuaternion.RepresentsRotation.unit
attribute [requirement "R20" proves "unit-quaternion-represents-one-rotation"]
  SpiceQuaternion.unique_rotation
attribute [requirement "R20" proves "quaternion-of-rotation-represents-its-matrix"]
  SpiceQuaternion.RepresentsRotation.matrix
attribute [requirement "R20" proves "quaternion-product-represents-composition"]
  SpiceQuaternion.RepresentsRotation.mul

end PropertyKindCalculus
end Blanket
