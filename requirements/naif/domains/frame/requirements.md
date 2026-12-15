### Vocabulary in scope

New at this step:
- SPICE-style quaternion — another name for *SPICE quaternion*, carried from NAIF quaternion terminology (en)
- *reference frame* has *frame name* — verb
- *reference frame* has *frame ID code* — verb
- *reference frame* has *frame class* — verb
- *fixed offset frame* has *frame definition* — verb
- *reference frame* has *frame center* — verb
- *rotation matrix* converts vectors from *fixed offset frame* to *relative frame* — verb
- *frame definition* states *rotation matrix* — verb
- *frame definition* states *Euler angle* — verb
- *frame definition* states *SPICE quaternion* — verb
- *Euler angle* is expressed in *angle unit* — verb

Carried from earlier steps:
- NAIF reference frame terminology (en): reference frame, reference system, frame center, frame name, frame ID code, frame class, inertial frame, PCK frame, CK frame, fixed offset frame, dynamic frame, switch frame, relative frame, frame definition, text kernel, angle unit, International Celestial Reference System, International Celestial Reference Frame, J2000, DEGREES, RADIANS, ARCSECONDS, ARCMINUTES, HOURANGLE, MINUTEANGLE, SECONDANGLE
- NAIF quaternion terminology (en): vector, quaternion, unit quaternion, quaternion style, SPICE style, Engineering style, SPICE quaternion, engineering quaternion, scalar part, vector part, SPICE quaternion product
- NAIF rotation terminology (en): matrix, linear mapping, rotation, orthogonal matrix, rotation matrix, transpose, matrix product, coordinate system, coordinate axis, x-axis, y-axis, z-axis, angle, rotation angle, radian, vector rotation, right hand rule, counterclockwise rotation, rotation axis, Euler angle, orthonormal basis, right-handed basis, determinant, reflection, tolerance, coordinate system rotation

Rules at this step:
- it is necessary that each reference frame has exactly one frame name (Frames Required Reading, Specifying a New Frame)
- it is necessary that each reference frame has exactly one frame ID code (Frames Required Reading, Specifying a New Frame)
- it is necessary that each reference frame has exactly one frame class (Frames Required Reading, Specifying a New Frame)
- it is necessary that each reference frame has exactly one frame center (Frames Required Reading, Specifying a New Frame)
- it is necessary that no inertial frame is a fixed offset frame (Frames Required Reading, Frame Classes)
- it is necessary that each fixed offset frame is offset from exactly one relative frame (Frames Required Reading, TK Frames)
- it is necessary that each fixed offset frame has exactly one frame definition (Frames Required Reading, TK Frames)
- it is necessary that each fixed offset frame, each relative frame, if the fixed offset frame is offset from the relative frame, then exactly one rotation matrix converts vectors from the fixed offset frame to the relative frame (Frames Required Reading, TK Frames)
- it is necessary that each frame definition states exactly one rotation matrix or states exactly one SPICE-style quaternion or states some Euler angle (Frames Required Reading, TK Frames)
- it is necessary that each frame definition, if the frame definition states some rotation matrix, then it is not the case that the frame definition states some SPICE-style quaternion (Frames Required Reading, TK Frames)
- it is necessary that each frame definition, if the frame definition states some rotation matrix, then it is not the case that the frame definition states some Euler angle (Frames Required Reading, TK Frames)
- it is necessary that each frame definition, if the frame definition states some SPICE-style quaternion, then it is not the case that the frame definition states some Euler angle (Frames Required Reading, TK Frames)
- it is necessary that each frame definition, if the frame definition states some Euler angle, then the frame definition states exactly 3 Euler angle (Frames Required Reading, Defining a TK Frame Using Euler Angles)
- it is necessary that each Euler angle is expressed in exactly one angle unit (Frames Required Reading, Defining a TK Frame Using Euler Angles)
- it is necessary that each frame definition, each SPICE-style quaternion, if the frame definition states the SPICE-style quaternion, then the SPICE-style quaternion has unit length (Frames Required Reading, Defining a TK Frame Using a SPICE-style Quaternion)
- it is necessary that ICRF is a realization of ICRS (Frames Required Reading, ICRF vs J2000)
