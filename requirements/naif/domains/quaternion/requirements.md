### Vocabulary in scope

New at this step:
- *quaternion* has unit length — verb
- *quaternion* represents *rotation matrix* — verb
- *quaternion*1 is the negative of *quaternion*2 — verb
- *quaternion* is of *quaternion style* — verb
- *SPICE quaternion*1 is the SPICE quaternion product of *SPICE quaternion*2 and *SPICE quaternion*3 — verb
- *quaternion*1 is the conjugate of *quaternion*2 — verb
- *SPICE quaternion* represents *rotation* — verb
- *rotation* is represented by *SPICE quaternion* — verb
- *quaternion* has *scalar part* — verb
- *quaternion* has *vector part* — verb

Carried from earlier steps:
- NAIF quaternion terminology (en): vector, quaternion, unit quaternion, quaternion style, SPICE style, Engineering style, SPICE quaternion, engineering quaternion, scalar part, vector part, SPICE quaternion product, quaternion conjugate
- NAIF rotation terminology (en): matrix, linear mapping, rotation, orthogonal matrix, rotation matrix, transpose, matrix product, coordinate system, coordinate axis, x-axis, y-axis, z-axis, angle, rotation angle, vector rotation, right hand rule, counterclockwise rotation, rotation axis, Euler angle, orthonormal basis, right-handed basis, determinant, reflection, tolerance, coordinate system rotation, angle unit, DEGREES, RADIANS, ARCSECONDS, ARCMINUTES, HOURANGLE, MINUTEANGLE, SECONDANGLE

Rules at this step:
- it is necessary that each SPICE quaternion is of SPICE style (m2q_c, Particulars, Quaternion Styles)
- it is necessary that each engineering quaternion is of Engineering style (m2q_c, Particulars, Quaternion Styles)
- it is necessary that each quaternion is of at most one quaternion style (m2q_c, Particulars, Quaternion Styles)
- it is necessary that no SPICE quaternion is an engineering quaternion (m2q_c, Particulars, Quaternion Styles)
- it is necessary that each quaternion has exactly one scalar part (m2q_c, Particulars, SPICE Quaternion Multiplication Formula)
- it is necessary that each quaternion has exactly one vector part (m2q_c, Particulars, SPICE Quaternion Multiplication Formula)
- it is necessary that each unit quaternion has unit length (m2q_c, Particulars)
- it is necessary that each SPICE quaternion, each rotation matrix, if the SPICE quaternion represents the rotation matrix, then the SPICE quaternion has unit length (m2q_c, Particulars, Associating SPICE Quaternions with Rotation Matrices)
- it is necessary that each SPICE quaternion, if the SPICE quaternion has unit length, then the SPICE quaternion represents exactly one rotation matrix (q2m_c, Particulars)
- it is necessary that each quaternion1, each quaternion2, each rotation matrix, if the quaternion1 is the negative of the quaternion2 and the quaternion2 represents the rotation matrix, then the quaternion1 represents the rotation matrix (m2q_c, Particulars, Relationship between SPICE and Engineering Quaternions)
- it is necessary that each engineering quaternion is equivalent to exactly one SPICE quaternion (m2q_c, Particulars, Relationship between SPICE and Engineering Quaternions)
- it is necessary that each engineering quaternion, each SPICE quaternion, each rotation matrix, if the engineering quaternion is equivalent to the SPICE quaternion and the engineering quaternion represents the rotation matrix, then the SPICE quaternion represents the rotation matrix (m2q_c, Particulars, Relationship between SPICE and Engineering Quaternions)
- it is necessary that each SPICE quaternion1, each SPICE quaternion2, each SPICE quaternion3, each rotation matrix1, each rotation matrix2, each rotation matrix3, if the SPICE quaternion1 is the SPICE quaternion product of the SPICE quaternion2 and the SPICE quaternion3 and the SPICE quaternion2 represents the rotation matrix2 and the SPICE quaternion3 represents the rotation matrix3 and the rotation matrix1 is the matrix product of the rotation matrix2 and the rotation matrix3, then the SPICE quaternion1 represents the rotation matrix1 (qxq_c, Particulars)
- it is necessary that each quaternion1, exactly one quaternion is the conjugate of the quaternion1 (Rotations Required Reading, Definitions)
- it is necessary that each rotation is represented by exactly 2 SPICE quaternion (Rotations Required Reading, q2m_c and m2q_c are approximate inverses of each other; Rotations Required Reading, Quaternions)
- it is necessary that each SPICE quaternion, each rotation, if the SPICE quaternion represents the rotation, then the SPICE quaternion has unit length (Rotations Required Reading, Quaternions)
- it is necessary that each SPICE quaternion, if the SPICE quaternion has unit length, then the SPICE quaternion represents exactly one rotation (Rotations Required Reading, Definitions)
- it is necessary that each SPICE quaternion, each rotation, each rotation matrix, if the SPICE quaternion represents the rotation and the rotation matrix represents the rotation, then the SPICE quaternion represents the rotation matrix (Rotations Required Reading, Formation of a rotation matrix from a quaternion)
- it is necessary that each SPICE quaternion1, each SPICE quaternion2, each SPICE quaternion3, each rotation1, each rotation2, each rotation3, if the SPICE quaternion1 is the SPICE quaternion product of the SPICE quaternion2 and the SPICE quaternion3 and the SPICE quaternion2 represents the rotation2 and the SPICE quaternion3 represents the rotation3 and the rotation1 is the composition of the rotation2 with the rotation3, then the SPICE quaternion1 represents the rotation1 (Rotations Required Reading, Definitions)
