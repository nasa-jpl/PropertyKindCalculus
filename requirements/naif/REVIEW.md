# Review package: terms and requirements drawn from NAIF's documents on rotations, quaternions and frames

This document is for a reviewer who knows NAIF's conventions. It can be read on its own; no
knowledge of Lean, of SBVR or of this repository is needed.

## What is asked

PropertyKindCalculus is a formalization of metrology in Lean. Its treatment of reference frames is
being redone on NAIF's conventions ([issue #143](https://github.com/nasa-jpl/PropertyKindCalculus/issues/143)).
Before any Lean is written, the conventions for fixed rotations between frames were written down
in three steps, each of which can go wrong:

1. **Terms.** 63 terms were taken from NAIF's documents, each with the words of the document it
   rests on. A term has a definition only where a document gives one; 57 have none.
2. **Relations.** 34 relations between terms were named ("a coordinate system rotation is about
   a coordinate axis"), so that sentences can be built from them.
3. **Requirements.** 48 one-sentence requirements were written over the terms and relations,
   each naming the NAIF passage it restates.

The Lean definitions and proofs will be checked against these, so an error here becomes an error
everywhere. The review asks five questions:

1. **Are the terms right?** Is each term NAIF's, used in NAIF's sense, with the right preferred
   name among its synonyms? Where the definition column says none, is there a definition NAIF
   would give or point to?
2. **Is each requirement correct?** Does the sentence say what NAIF means in the passage beside
   it?
3. **Are the conventions read correctly?** [Conventions](#conventions) lists the formulas the
   Lean definitions will copy. Is each the right one, read in the right direction?
4. **Is anything essential missing** for fixed rotations between frames? [Known gaps](#known-gaps)
   lists what is already known to be absent.
5. **The specific questions** in [Questions for the reviewer](#questions-for-the-reviewer).

A suggested order, if time is short: Conventions, the questions, then the requirements of each
domain, then its terms.

Out of scope: time-dependent frames (PCK, CK, dynamic, switch), clocks and time systems, states
and angular velocity, frame centers and aberration corrections, and the Lean code. These are later
stages of issue #143.

## How to comment

Every item has an identifier that will not change:

| Identifier | Item |
|---|---|
| `C-n` | a convention |
| `RT-n`, `QT-n`, `FT-n` | a term of the rotation, quaternion or frame dictionary |
| `RV-n`, `QV-n`, `FV-n` | a relation |
| `R-n`, `Q-n`, `F-n` | a requirement |
| `G-n` | a known gap |
| `X-n` | a question |

Either:

- comment on the line of this file in the pull request (tab "Files changed", this file, the `+`
  beside a row), one comment for each finding; or
- reply by email or in a meeting, naming the identifiers.

An item with no comment is taken as not objected to, not as approved. Each finding gets its own
reply, with the change made for it.

## How to read the tables

- **Terms.** The term in bold is the preferred one; "also" lists synonyms found in the documents.
  "A kind of" names the more general term. The quoted words are where the term occurs in the
  document, not its definition.
- **Relations.** The words in italics are terms; the rest is the wording used in the sentences.
- **Requirements.** The sentences are in SBVR Structured English, which a program parses, so they
  are stiffer than prose. "It is necessary that each A, each B, if the A ... the B, then ..."
  means "for every A and every B, if ... then ...". A number after a term ("rotation matrix1",
  "rotation matrix2") distinguishes two things of one kind. The identifier links to the
  requirement in its file, and the last column to the section of NAIF's page.

The passages were copied from NAIF's pages as retrieved in December 2026; the copies are under
`domains/*/source/`. This document was generated from the dictionaries and requirement files as of
commit `e357962f`.

## Conventions

Structured English states relations, not equations, so these formulas are not requirements. They
are what the Lean definitions will copy, and so are the most important items to confirm.

| ID | Convention as read | Where |
|---|---|---|
| C-1 | `[w]_i` is the matrix that rotates the coordinate system by `w` radians about axis `i`, and so rotates vectors by `-w`. About the third axis it is `[[cos w, sin w, 0], [-sin w, cos w, 0], [0, 0, 1]]` (rows), and likewise for the first and second axes as `rotate_c` prints them. | [Rotations Required Reading, Notation](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Notation); [`rotate_c`, Particulars](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/rotate_c.html#Particulars) |
| C-2 | For a TK frame given by Euler angles, `M = [angle_1]_axis_1 [angle_2]_axis_2 [angle_3]_axis_3`, and `M` converts vectors from the TK frame to the RELATIVE frame: `V_relative = M * V_tkframe`. | [Frames Required Reading, Defining a TK Frame Using Euler Angles](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#Defining%20a%20TK%20Frame%20Using%20Euler%20Angles); [TK Frames](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#TK%20Frames) |
| C-3 | `eul2m_c` returns `r = [angle3]_axis3 [angle2]_axis2 [angle1]_axis1`, where `angle3` and `axis3` are the first arguments of the function. The leftmost factor is thus the first argument, as in C-2, although the numbering runs the other way. | [`eul2m_c`, Detailed_Output](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/eul2m_c.html#Detailed_Output) |
| C-4 | A unit SPICE quaternion `(q0, q1, q2, q3)` represents the matrix with rows `[1 - 2(q2² + q3²), 2(q1 q2 - q0 q3), 2(q1 q3 + q0 q2)]`, `[2(q1 q2 + q0 q3), 1 - 2(q1² + q3²), 2(q2 q3 - q0 q1)]`, `[2(q1 q3 - q0 q2), 2(q2 q3 + q0 q1), 1 - 2(q1² + q2²)]`. For a rotation by `theta` about unit vector `A`, `q = ±(cos(theta/2), sin(theta/2) A)`. | [`m2q_c`, Particulars](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| C-5 | The SPICE quaternion product is `q1*q2 = (s1 s2 - <v1,v2>) + (s1 v2 + s2 v1 + v1 x v2)`, and if `q1`, `q2` represent `m1`, `m2` then `q1*q2` represents `m1*m2`. | [`qxq_c`, Particulars](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/qxq_c.html#Particulars) |
| C-6 | The engineering quaternion `(q0, q1, q2, q3)` is equivalent to the SPICE quaternion `(q3, -q0, -q1, -q2)`: the scalar moves from last to first and the vector part changes sign. | [`m2q_c`, Particulars](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| C-7 | The conjugate of `q = s + v` is `s - v`. The product is associative and not commutative; the conjugate of `q1*q2` is the conjugate of `q2` times the conjugate of `q1`; `q` times its conjugate is the square of its norm; `i*j = k`, `j*k = i`, `k*i = j`, and `i*i = j*j = k*k = -1`. | [Rotations Required Reading, Quaternion arithmetic](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Quaternion%20arithmetic) |
| C-8 | If quaternions `Q1` and `Q2` represent rotations `R1` and `R2`, then `Q2*Q1` represents `R2(R1)`, the rotation that applies `R1` first. | [Rotations Required Reading, Quaternion arithmetic, Definitions](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Definitions) |

## Rotations

### Rotations: terms

| ID | Term | Kind | Definition | NAIF's words it rests on | Document |
|---|---|---|---|---|---|
| RT-1 | **matrix** |  | *none in the sources* | "3 by 3 matrix" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-2 | **linear mapping** |  | *none in the sources* | "A rotation R is a linear mapping" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-3 | **rotation** | a kind of linear mapping | *none in the sources* | "A rotation R is a linear mapping" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-4 | **orthogonal matrix** | a kind of matrix | matrix whose columns form an orthonormal set | "Any matrix whose columns form an orthonormal set"; "is called an ``orthogonal'' matrix" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-5 | **rotation matrix** | a kind of matrix | 3 by 3 matrix whose columns form an orthonormal set, and whose third column is the cross product of the first two | "a 3 by 3 matrix whose columns form an orthonormal set, and whose third column is the cross product of the first two"; "A ``rotation matrix'' M is" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-6 | **transpose** |  | *none in the sources* | "the transpose of R is also a rotation matrix" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-7 | **matrix product** |  | *none in the sources* | "the product of a sequence of rotation matrices is a rotation matrix" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-8 | **coordinate system** |  | *none in the sources* | "rotates a coordinate system" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-9 | **coordinate axis** |  | *none in the sources* | "about the ith coordinate axis" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-10 | **x-axis** | one coordinate axis | *none in the sources* | "A rotation about the first, i.e. x-axis" | [`rotate_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/rotate_c.html) |
| RT-11 | **y-axis** | one coordinate axis | *none in the sources* | "A rotation about the second, i.e. y-axis" | [`rotate_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/rotate_c.html) |
| RT-12 | **z-axis** | one coordinate axis | *none in the sources* | "a rotation about the third, i.e. z-axis" | [`rotate_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/rotate_c.html) |
| RT-13 | **angle** |  | *none in the sources* | "all angles in this document are measured in radians" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-14 | **rotation angle** | a kind of angle | *none in the sources* | "signs of rotation angles" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-15 | **vector rotation** | a kind of rotation | *none in the sources* | "``vector rotations,''" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-16 | **right hand rule** | one named thing | *none in the sources* | "the ``right hand rule'' is in effect at all times" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-17 | **counterclockwise rotation** | a kind of rotation | *none in the sources* | "counterclockwise rotations about an axis have positive measure" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-18 | **rotation axis** |  | *none in the sources* | "called the rotation axis" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-19 | **Euler angle** | a kind of rotation angle | *none in the sources* | "Euler angles, and axis-angle pairs" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-20 | **orthonormal basis** |  | *none in the sources* | "Given a rotation R and an orthonormal basis B" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-21 | **right-handed basis** |  | *none in the sources* | "they form a right-handed basis" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-22 | **determinant** |  | *none in the sources* | "The determinant of the matrix" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-23 | **reflection** |  | *none in the sources* | "rules out the possibility that R is a ``reflection.''" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-24 | **tolerance** |  | *none in the sources* | "within a specified tolerance" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-25 | **coordinate system rotation** (also: coordinate rotation) | a kind of rotation | *none in the sources* | "referring to routines as ``coordinate system rotations''"; "perform coordinate rotations" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-26 | **angle unit** |  | *none in the sources* | "The units associated with the three Euler angles" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| RT-27 | **DEGREES** | one angle unit | *none in the sources* | "'DEGREES'" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| RT-28 | **RADIANS** (also: radian) | one angle unit | *none in the sources* | "'RADIANS'"; "measured in radians" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html); [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |
| RT-29 | **ARCSECONDS** | one angle unit | *none in the sources* | "'ARCSECONDS'" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| RT-30 | **ARCMINUTES** | one angle unit | *none in the sources* | "'ARCMINUTES'" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| RT-31 | **HOURANGLE** | one angle unit | *none in the sources* | "'HOURANGLE'" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| RT-32 | **MINUTEANGLE** | one angle unit | *none in the sources* | "'MINUTEANGLE'" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| RT-33 | **SECONDANGLE** | one angle unit | *none in the sources* | "'SECONDANGLE'" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |

### Rotations: relations

| ID | Relation | NAIF's words it rests on |
|---|---|---|
| RV-1 | *rotation matrix* represents *rotation* | "the matrix representation of R relative to B is a rotation matrix" |
| RV-2 | *coordinate system rotation* is about *coordinate axis* | "w radians about the ith coordinate axis" |
| RV-3 | *coordinate system rotation* is by *rotation angle* | "describes the rotation of the COORDINATE system through angle radians" |
| RV-4 | *coordinate system rotation* rotates *coordinate system* | "Matrix that rotates a coordinate system by" |
| RV-5 | *matrix* is the transpose of *matrix* | Rotations Required Reading, Inverses of rotation matrices: "the transpose of R is also a rotation matrix" |
| RV-6 | *matrix* is the matrix product of *matrix* and *matrix* | Rotations Required Reading, Composition of rotations: "the product of a sequence of rotation matrices is a rotation matrix" |
| RV-7 | *rotation* is the composition of *rotation* with *rotation* | Rotations Required Reading, Composition of rotations: "Suppose R1 and R2 are rotation mappings, and for any vector v, R3(v) = R2 ( R1(v) )"; R3 is the composition of R2 with R1 |
| RV-8 | *matrix* has determinant one | Rotations Required Reading, Validating a rotation matrix: "The determinant of the matrix formed by unitizing the columns of the input matrix is 1" |
| RV-9 | *matrix* has columns that form *right-handed basis* | the same passage: "they form a right-handed basis" |
| RV-10 | *rotation* has positive measure | Rotations Required Reading, Notation: "counterclockwise rotations about an axis have positive measure" |
| RV-11 | *angle* is measured in *angle unit* | Rotations Required Reading, Notation: "all angles in this document are measured in radians" |
| RV-12 | *Euler angle* is about *coordinate axis* | eul2m_c, Detailed_Output: "a rotation matrix representing the composition of the rotations defined by the input angle-axis pairs" |

### Rotations: requirements

| ID | Requirement | NAIF passage it restates | Where |
|---|---|---|---|
| [R-1](domains/rotation/requirements.yaml#L41) | It is necessary that each coordinate system rotation is about exactly one coordinate axis. | "[w]i: Matrix that rotates a coordinate system by w radians about the ith coordinate axis (and rotates vectors by -w radians about the same axis)." | [Rotations Required Reading, Notation](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Notation) |
| [R-2](domains/rotation/requirements.yaml#L44) | It is necessary that each coordinate system rotation is by exactly one rotation angle. | "[w]i: Matrix that rotates a coordinate system by w radians about the ith coordinate axis (and rotates vectors by -w radians about the same axis)." | [Rotations Required Reading, Notation](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Notation) |
| [R-3](domains/rotation/requirements.yaml#L50) | It is necessary that no coordinate system rotation is a vector rotation. | "a rotation of a vector by an angle `theta' can be viewed as rotating the coordinate system by -`theta'. We try to avoid confusion here by referring to routines as ``coordinate system rotations'' or ``vector rotations,''" | [Rotations Required Reading, A word of warning](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#A%20word%20of%20warning) |
| [R-4](domains/rotation/requirements.yaml#L55) | It is necessary that each counterclockwise rotation has positive measure. | "About directions: the ``right hand rule'' is in effect at all times in this document, so counterclockwise rotations about an axis have positive measure." | [Rotations Required Reading, Notation](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Notation) |
| [R-5](domains/rotation/requirements.yaml#L61) | It is necessary that each angle is measured in exactly one angle unit. | "About angles: all angles in this document are measured in radians." and, in Frames Required Reading, "3. The units associated with the three Euler angles. The recognized units are: 'DEGREES', 'RADIANS', 'ARCSECONDS', 'ARCMINUTES' 'HOURANGLE', 'MINUTEANGLE', 'SECONDANGLE'." | [Rotations Required Reading, Notation](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Notation); [Frames Required Reading, Defining a TK Frame Using Euler Angles](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#Defining%20a%20TK%20Frame%20Using%20Euler%20Angles) |
| [R-6](domains/rotation/requirements.yaml#L65) | It is necessary that each coordinate system rotation, each rotation angle, if the coordinate system rotation is by the rotation angle, then the rotation angle is measured in RADIANS. | "[w]i: Matrix that rotates a coordinate system by w radians about the ith coordinate axis" | [Rotations Required Reading, Notation](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Notation) |
| [R-7](domains/rotation/requirements.yaml#L71) | It is necessary that each rotation matrix is an orthogonal matrix. | "A ``rotation matrix'' M is a 3 by 3 matrix whose columns form an orthonormal set, and whose third column is the cross product of the first two." "Any matrix whose columns form an orthonormal set is called an ``orthogonal'' matrix." | [Rotations Required Reading, Definition of rotation and orthogonal matrix](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Definition%20of%20rotation%20and%20orthogonal%20matrix) |
| [R-8](domains/rotation/requirements.yaml#L77) | It is necessary that each rotation matrix has determinant one. | "The determinant of the matrix formed by unitizing the columns of the input matrix is 1, within a specified tolerance. This criterion ensures that the columns of the matrix are nearly orthogonal, and that they form a right-handed basis." | [Rotations Required Reading, Validating a rotation matrix](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Validating%20a%20rotation%20matrix) |
| [R-9](domains/rotation/requirements.yaml#L80) | It is necessary that each rotation matrix has columns that form some right-handed basis. | "The determinant of the matrix formed by unitizing the columns of the input matrix is 1, within a specified tolerance. This criterion ensures that the columns of the matrix are nearly orthogonal, and that they form a right-handed basis." | [Rotations Required Reading, Validating a rotation matrix](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Validating%20a%20rotation%20matrix) |
| [R-10](domains/rotation/requirements.yaml#L85) | It is necessary that each matrix, each rotation matrix, if the matrix is the transpose of the rotation matrix, then the matrix is a rotation matrix. | "This shows that the rows of R form an orthonormal set as well, and that the transpose of R is also a rotation matrix." | [Rotations Required Reading, Inverses of rotation matrices](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Inverses%20of%20rotation%20matrices) |
| [R-11](domains/rotation/requirements.yaml#L89) | It is necessary that each matrix, each rotation matrix1, each rotation matrix2, if the matrix is the matrix product of the rotation matrix1 and the rotation matrix2, then the matrix is a rotation matrix. | "It follows that the product of a sequence of rotation matrices is a rotation matrix." | [Rotations Required Reading, Composition of rotations](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Composition%20of%20rotations) |
| [R-12](domains/rotation/requirements.yaml#L94) | It is necessary that each rotation1, each rotation2, exactly one rotation is the composition of the rotation1 with the rotation2. | "That's all we need to verify that the composition of a sequence of rotations is a rotation." "Suppose R1 and R2 are rotation mappings, and for any vector v, R3(v) = R2 ( R1(v) )." | [Rotations Required Reading, Composition of rotations](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Composition%20of%20rotations) |
| [R-13](domains/rotation/requirements.yaml#L99) | It is necessary that each rotation matrix represents some rotation. | "Given a rotation R and an orthonormal basis B, the matrix representation of R relative to B is a rotation matrix." | [Rotations Required Reading, Definition of rotation and orthogonal matrix](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Definition%20of%20rotation%20and%20orthogonal%20matrix) |
| [R-14](domains/rotation/requirements.yaml#L104) | It is necessary that each Euler angle is about exactly one coordinate axis. | "the basis that `r' transforms vectors to is created by rotating the original coordinate axes first by `angle1' radians about the coordinate axis indexed by `axis1'" | [`eul2m_c`, Detailed_Output](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/eul2m_c.html#Detailed_Output) |

## Quaternions

### Quaternions: terms

| ID | Term | Kind | Definition | NAIF's words it rests on | Document |
|---|---|---|---|---|---|
| QT-1 | **vector** |  | *none in the sources* | "4-dimensional vector" | [`m2q_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html) |
| QT-2 | **quaternion** |  | *none in the sources* | "There are different "styles" of quaternions" | [`m2q_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html) |
| QT-3 | **unit quaternion** | a kind of vector | 4-dimensional vector for which the sum of the squares of the components is 1 | "a 4-dimensional vector for which the sum of the squares of the components is 1"; "A unit quaternion is" | [`m2q_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html) |
| QT-4 | **quaternion style** |  | *none in the sources* | "Quaternion styles are characterized by" | [`m2q_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html) |
| QT-5 | **SPICE style** | one quaternion style | *none in the sources* | "- "SPICE"" | [`m2q_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html) |
| QT-6 | **Engineering style** | one quaternion style | *none in the sources* | "- "Engineering"" | [`m2q_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html) |
| QT-7 | **SPICE quaternion** | a kind of quaternion | *none in the sources* | "Given a SPICE quaternion" | [`m2q_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html) |
| QT-8 | **engineering quaternion** | a kind of quaternion | *none in the sources* | "Given an engineering quaternion" | [`m2q_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html) |
| QT-9 | **scalar part** |  | *none in the sources* | "scalar part greater than" | [`m2q_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html) |
| QT-10 | **vector part** |  | *none in the sources* | "respective scalar and vector parts" | [`m2q_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html) |
| QT-11 | **SPICE quaternion product** (also: quaternion product) |  | *none in the sources* | "Then the SPICE quaternion product is"; "then the quaternion product" | [`m2q_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html); [`qxq_c`](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/qxq_c.html) |
| QT-12 | **quaternion conjugate** (also: conjugate) | a kind of quaternion | *none in the sources* | "We define the ``conjugate'' of the quaternion" | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) |

### Quaternions: relations

| ID | Relation | NAIF's words it rests on |
|---|---|---|
| QV-1 | *engineering quaternion* is equivalent to *SPICE quaternion* | "the equivalent SPICE quaternion is" |
| QV-2 | *scalar part* is part of *quaternion* | "respective scalar and vector parts" |
| QV-3 | *vector part* is part of *quaternion* | "respective scalar and vector parts" |
| QV-4 | *quaternion* has unit length | m2q_c, Particulars: "if the unit-length SPICE quaternion q represents M" |
| QV-5 | *quaternion* represents *rotation matrix* | m2q_c, Particulars: "the SPICE quaternions representing M are", "the engineering quaternions representing M are" |
| QV-6 | *quaternion* is the negative of *quaternion* | m2q_c, Particulars: "if a quaternion q represents a rotation matrix M, then -q represents M as well" |
| QV-7 | *quaternion* is of *quaternion style* | m2q_c, Particulars: "There are different "styles" of quaternions" |
| QV-8 | *SPICE quaternion* is the SPICE quaternion product of *SPICE quaternion* and *SPICE quaternion* | qxq_c, Particulars: "Then the SPICE quaternion product is" |
| QV-9 | *quaternion* is the conjugate of *quaternion* | Rotations Required Reading, Quaternion arithmetic, Definitions: "We define the ``conjugate'' of the quaternion q = s + v as q* = s - v." |
| QV-10 | *SPICE quaternion* represents *rotation* | Rotations Required Reading, Quaternions: "Unit quaternions may be associated with rotations in the following way: if a rotation R has unit vector n = (n1, n2, n3) as an axis and w as a rotation angle, then we represent R by Q = ( cos(w/2), sin(w/2) n1, sin(w/2) n2, sin(w/2) n3 )." |
| QV-11 | *rotation* is represented by *SPICE quaternion* | Rotations Required Reading, Quaternions: "Unit quaternions may be associated with rotations in the following way: if a rotation R has unit vector n = (n1, n2, n3) as an axis and w as a rotation angle, then we represent R by Q = ( cos(w/2), sin(w/2) n1, sin(w/2) n2, sin(w/2) n3 )." |

### Quaternions: requirements

| ID | Requirement | NAIF passage it restates | Where |
|---|---|---|---|
| [Q-1](domains/quaternion/requirements.yaml#L44) | It is necessary that each SPICE quaternion is of SPICE style. | "Two of the commonly used styles are - "SPICE" ... - "Engineering"" | [`m2q_c`, Particulars, Quaternion Styles](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| [Q-2](domains/quaternion/requirements.yaml#L47) | It is necessary that each engineering quaternion is of Engineering style. | "Two of the commonly used styles are - "SPICE" ... - "Engineering"" | [`m2q_c`, Particulars, Quaternion Styles](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| [Q-3](domains/quaternion/requirements.yaml#L52) | It is necessary that each quaternion is of at most one quaternion style. | "Quaternion styles are characterized by - The order of quaternion elements - The quaternion multiplication formula - The convention for associating quaternions with rotation matrices" | [`m2q_c`, Particulars, Quaternion Styles](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| [Q-4](domains/quaternion/requirements.yaml#L55) | It is necessary that no SPICE quaternion is an engineering quaternion. | "Quaternion styles are characterized by - The order of quaternion elements - The quaternion multiplication formula - The convention for associating quaternions with rotation matrices" | [`m2q_c`, Particulars, Quaternion Styles](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| [Q-5](domains/quaternion/requirements.yaml#L60) | It is necessary that each quaternion has exactly one scalar part. | "Given a SPICE quaternion Q = ( q0, q1, q2, q3 ) ... we can represent Q using "scalar + vector" notation as follows: s = q0 = cos(theta/2), v = ( q1, q2, q3 ) = sin(theta/2) * A" | [`m2q_c`, Particulars, SPICE Quaternion Multiplication Formula](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| [Q-6](domains/quaternion/requirements.yaml#L63) | It is necessary that each quaternion has exactly one vector part. | "Given a SPICE quaternion Q = ( q0, q1, q2, q3 ) ... we can represent Q using "scalar + vector" notation as follows: s = q0 = cos(theta/2), v = ( q1, q2, q3 ) = sin(theta/2) * A" | [`m2q_c`, Particulars, SPICE Quaternion Multiplication Formula](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| [Q-7](domains/quaternion/requirements.yaml#L68) | It is necessary that each unit quaternion has unit length. | "A unit quaternion is a 4-dimensional vector for which the sum of the squares of the components is 1." | [`m2q_c`, Particulars](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| [Q-8](domains/quaternion/requirements.yaml#L73) | It is necessary that each SPICE quaternion, each rotation matrix, if the SPICE quaternion represents the rotation matrix, then the SPICE quaternion has unit length. | "Then if the unit-length SPICE quaternion q represents M, where q = (q0, q1, q2, q3) the elements of M are derived from the elements of q as follows" | [`m2q_c`, Particulars, Associating SPICE Quaternions with Rotation Matrices](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| [Q-9](domains/quaternion/requirements.yaml#L78) | It is necessary that each SPICE quaternion, if the SPICE quaternion has unit length, then the SPICE quaternion represents exactly one rotation matrix. | "Every rotation is represented by a unique orthogonal matrix; this routine returns that unique rotation matrix corresponding to `q'." | [`q2m_c`, Particulars](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/q2m_c.html#Particulars) |
| [Q-10](domains/quaternion/requirements.yaml#L83) | It is necessary that each quaternion1, each quaternion2, each rotation matrix, if the quaternion1 is the negative of the quaternion2 and the quaternion2 represents the rotation matrix, then the quaternion1 represents the rotation matrix. | "For both styles of quaternions, if a quaternion q represents a rotation matrix M, then -q represents M as well." | [`m2q_c`, Particulars, Relationship between SPICE and Engineering Quaternions](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| [Q-11](domains/quaternion/requirements.yaml#L88) | It is necessary that each engineering quaternion is equivalent to exactly one SPICE quaternion. | "Given an engineering quaternion QENG = ( q0, q1, q2, q3 ) the equivalent SPICE quaternion is QSPICE = ( q3, -q0, -q1, -q2 )" | [`m2q_c`, Particulars, Relationship between SPICE and Engineering Quaternions](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| [Q-12](domains/quaternion/requirements.yaml#L93) | It is necessary that each engineering quaternion, each SPICE quaternion, each rotation matrix, if the engineering quaternion is equivalent to the SPICE quaternion and the engineering quaternion represents the rotation matrix, then the SPICE quaternion represents the rotation matrix. | "Then the SPICE quaternions representing M are ... while the engineering quaternions representing M are ...": the two displayed forms are related by the conversion above | [`m2q_c`, Particulars, Relationship between SPICE and Engineering Quaternions](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html#Particulars) |
| [Q-13](domains/quaternion/requirements.yaml#L100) | It is necessary that each SPICE quaternion1, each SPICE quaternion2, each SPICE quaternion3, each rotation matrix1, each rotation matrix2, each rotation matrix3, if the SPICE quaternion1 is the SPICE quaternion product of the SPICE quaternion2 and the SPICE quaternion3 and the SPICE quaternion2 represents the rotation matrix2 and the SPICE quaternion3 represents the rotation matrix3 and the rotation matrix1 is the matrix product of the rotation matrix2 and the rotation matrix3, then the SPICE quaternion1 represents the rotation matrix1. | "If `quat1' and `quat2' represent the rotation matrices `m1' and `m2' respectively, then the quaternion product quat1*quat1 represents the matrix product m1*m2". The page prints quat1*quat1; the rule reads it as quat1*quat2, which the formula above it and the example below it state. | [`qxq_c`, Particulars](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/qxq_c.html#Particulars) |
| [Q-14](domains/quaternion/requirements.yaml#L107) | It is necessary that each quaternion1, exactly one quaternion is the conjugate of the quaternion1. | Rotations Required Reading knows one style of quaternion. Its quaternion of a rotation, "Q = ( cos(w/2), sin(w/2) n1, sin(w/2) n2, sin(w/2) n3 )", has the form m2q_c gives for the SPICE style, so the rules drawn from it are stated of SPICE quaternions. "We define the ``conjugate'' of the quaternion q = s + v as q* = s - v." | [Rotations Required Reading, Definitions](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Definitions) |
| [Q-15](domains/quaternion/requirements.yaml#L112) | It is necessary that each rotation is represented by exactly 2 SPICE quaternion. | "since there are two quaternions that represent each rotation" and "this association is not unique: substituting (w + 2*pi) for w, we see that -Q is also a representation for R." | [Rotations Required Reading, q2m_c and m2q_c are approximate inverses of each other](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#q2m_c%20and%20m2q_c%20are%20approximate%20inverses%20of%20each%20other); [Rotations Required Reading, Quaternions](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Quaternions0) |
| [Q-16](domains/quaternion/requirements.yaml#L117) | It is necessary that each SPICE quaternion, each rotation, if the SPICE quaternion represents the rotation, then the SPICE quaternion has unit length. | "The quaternions that have norm equal to 1 are called ``unit quaternions.'' Unit quaternions may be associated with rotations in the following way" | [Rotations Required Reading, Quaternions](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Quaternions0) |
| [Q-17](domains/quaternion/requirements.yaml#L122) | It is necessary that each SPICE quaternion, if the SPICE quaternion has unit length, then the SPICE quaternion represents exactly one rotation. | "So the mapping from unit quaternions to rotations is a group homomorphism"; a mapping gives each unit quaternion one rotation | [Rotations Required Reading, Definitions](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Definitions) |
| [Q-18](domains/quaternion/requirements.yaml#L128) | It is necessary that each SPICE quaternion, each rotation, each rotation matrix, if the SPICE quaternion represents the rotation and the rotation matrix represents the rotation, then the SPICE quaternion represents the rotation matrix. | "let the quaternion q = c + s n ... represent a rotation R having unit axis vector n and rotation angle theta. ... then the matrix M representing R is ...", which the section reduces to the matrix of q that m2q_c prints | [Rotations Required Reading, Formation of a rotation matrix from a quaternion](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Formation%20of%20a%20rotation%20matrix%20from%20a%20quaternion) |
| [Q-19](domains/quaternion/requirements.yaml#L134) | It is necessary that each SPICE quaternion1, each SPICE quaternion2, each SPICE quaternion3, each rotation1, each rotation2, each rotation3, if the SPICE quaternion1 is the SPICE quaternion product of the SPICE quaternion2 and the SPICE quaternion3 and the SPICE quaternion2 represents the rotation2 and the SPICE quaternion3 represents the rotation3 and the rotation1 is the composition of the rotation2 with the rotation3, then the SPICE quaternion1 represents the rotation1. | "If quaternions Q1 and Q2 represent rotations R1 and R2, then Q2*Q1 represents R2(R1). So the mapping from unit quaternions to rotations is a group homomorphism, where the ``multiplication'' operation on the rotations is functional composition." | [Rotations Required Reading, Definitions](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html#Definitions) |

## Frames

### Frames: terms

| ID | Term | Kind | Definition | NAIF's words it rests on | Document |
|---|---|---|---|---|---|
| FT-1 | **reference frame** (also: frame) |  | *none in the sources* | "the name of the reference frame"; "A frame is used to specify the orientation of some object" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-2 | **reference system** |  | *none in the sources* | "International Celestial Reference System" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-3 | **frame center** (also: frame origin) |  | *none in the sources* | "the origin of the reference frame"; "is the center of the frame" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-4 | **frame name** |  | *none in the sources* | "frame names are designated by strings" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-5 | **frame ID code** (also: frame ID) |  | *none in the sources* | "Convert frame name to frame ID code"; "one to one correspondence between frame names and frame IDs" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-6 | **frame class** |  | *none in the sources* | "the concept of a frame class"; "of the ``class'' of the frame" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-7 | **inertial frame** | a kind of reference frame | *none in the sources* | "Inertial frames. These frames do not rotate" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-8 | **PCK frame** | a kind of reference frame | reference frame whose orientation with respect to inertial frames is supplied through either binary or text PCK files | "reference frames whose orientation with respect to inertial frames is supplied through either binary or text PCK files"; "PCK frames are reference frames" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-9 | **CK frame** | a kind of reference frame | reference frame whose orientation with respect to some other reference frame is supplied via a SPICE C-kernel | "reference frames whose orientation with respect to some other reference frame is supplied via a SPICE C-kernel"; "CK frames are reference frames" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-10 | **fixed offset frame** (also: TK frame, Text Kernel frame) | a kind of reference frame | reference frame for which orientation is constant with respect to another frame and is specified as part of the frame definition stored in a text kernel | "frames for which orientation is constant with respect to another frame and is specified as part of the frame definition stored in a text kernel"; "Fixed offset frames, i.e. frames for which" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-11 | **dynamic frame** | a kind of reference frame | *none in the sources* | "Dynamic frames, i.e. frames for which" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-12 | **switch frame** | a kind of reference frame | *none in the sources* | "Switch frames, i.e. frames that choose" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-13 | **relative frame** | a role | *none in the sources* | "name of relative frame"; "from the TK frame to the RELATIVE frame" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-14 | **frame definition** |  | *none in the sources* | "specified as part of the frame definition" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-15 | **text kernel** |  | *none in the sources* | "stored in a text kernel" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-16 | **International Celestial Reference System** (also: ICRS) | one reference system | *none in the sources* | "The International Celestial Reference System (ICRS)"; "(ICRS)" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-17 | **International Celestial Reference Frame** (also: ICRF) | one reference frame | *none in the sources* | "The International Celestial Reference Frame (ICRF)"; "(ICRF)" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |
| FT-18 | **J2000** (also: EME2000) | one inertial frame | *none in the sources* | "the J2000 (aka EME2000) reference frame"; "(aka EME2000)" | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) |

### Frames: relations

| ID | Relation | NAIF's words it rests on |
|---|---|---|
| FV-1 | *reference frame* is a realization of *reference system* | "are realizations of the ICRS" |
| FV-2 | *frame center* is part of *reference frame* | "The frame consists of a set of coordinate axes relative to some point" |
| FV-3 | *fixed offset frame* is offset from *relative frame* | "the frame, RELATIVE, from which the TK frame is offset" |
| FV-4 | *reference frame* has *frame name* | Specifying a New Frame: "1. the name of the frame, 2. the ID code for the frame, 3. the class number of the frame" |
| FV-5 | *reference frame* has *frame ID code* |  |
| FV-6 | *reference frame* has *frame class* |  |
| FV-7 | *fixed offset frame* has *frame definition* | TK Frames: "it can be specified in the FK along with the frame specification information" |
| FV-8 | *rotation matrix* converts vectors from *fixed offset frame* to *relative frame* | TK Frames: "a 3 by 3 matrix, M, that converts vectors from the TK frame to the RELATIVE frame by left multiplication" |
| FV-9 | *frame definition* states *rotation matrix* | TK Frames: "This rotation data can be provided in any of three ways" |
| FV-10 | *frame definition* states *Euler angle* |  |
| FV-11 | *frame definition* states *SPICE quaternion* |  |

### Frames: requirements

| ID | Requirement | NAIF passage it restates | Where |
|---|---|---|---|
| [F-1](domains/frame/requirements.yaml#L46) | It is necessary that each reference frame has exactly one frame name. | "This specification requires five pieces of information: 1. the name of the frame, 2. the ID code for the frame, 3. the class number of the frame, 4. the SPK ID code or name for the frame center" | [Frames Required Reading, Specifying a New Frame](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#Specifying%20a%20New%20Frame) |
| [F-2](domains/frame/requirements.yaml#L49) | It is necessary that each reference frame has exactly one frame ID code. | "This specification requires five pieces of information: 1. the name of the frame, 2. the ID code for the frame, 3. the class number of the frame, 4. the SPK ID code or name for the frame center" | [Frames Required Reading, Specifying a New Frame](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#Specifying%20a%20New%20Frame) |
| [F-3](domains/frame/requirements.yaml#L52) | It is necessary that each reference frame has exactly one frame class. | "This specification requires five pieces of information: 1. the name of the frame, 2. the ID code for the frame, 3. the class number of the frame, 4. the SPK ID code or name for the frame center" | [Frames Required Reading, Specifying a New Frame](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#Specifying%20a%20New%20Frame) |
| [F-4](domains/frame/requirements.yaml#L55) | It is necessary that each reference frame has exactly one frame center. | "This specification requires five pieces of information: 1. the name of the frame, 2. the ID code for the frame, 3. the class number of the frame, 4. the SPK ID code or name for the frame center" | [Frames Required Reading, Specifying a New Frame](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#Specifying%20a%20New%20Frame) |
| [F-5](domains/frame/requirements.yaml#L60) | It is necessary that no inertial frame is a fixed offset frame. | "The method by which a frame is related to some other frame is a function of the ``class'' of the frame." | [Frames Required Reading, Frame Classes](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#Frame%20Classes) |
| [F-6](domains/frame/requirements.yaml#L65) | It is necessary that each fixed offset frame is offset from exactly one relative frame. | "You need to supply information that indicates the frame, RELATIVE, from which the TK frame is offset." | [Frames Required Reading, TK Frames](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#TK%20Frames) |
| [F-7](domains/frame/requirements.yaml#L68) | It is necessary that each fixed offset frame has exactly one frame definition. | "You need to supply information that indicates the frame, RELATIVE, from which the TK frame is offset." | [Frames Required Reading, TK Frames](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#TK%20Frames) |
| [F-8](domains/frame/requirements.yaml#L75) | It is necessary that each fixed offset frame, each relative frame, if the fixed offset frame is offset from the relative frame, then exactly one rotation matrix converts vectors from the fixed offset frame to the relative frame. | "This rotation data can be provided in any of three ways: 1. as a 3 by 3 matrix, M, that converts vectors from the TK frame to the RELATIVE frame by left multiplication V_relative = M * V_tkframe 2. as a set of 3 Euler angles and axes that can be used to produce M 3. as a SPICE-style quaternion representing M." | [Frames Required Reading, TK Frames](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#TK%20Frames) |
| [F-9](domains/frame/requirements.yaml#L78) | It is necessary that each frame definition states exactly one rotation matrix or states exactly one SPICE-style quaternion or states some Euler angle. | "This rotation data can be provided in any of three ways: 1. as a 3 by 3 matrix, M, that converts vectors from the TK frame to the RELATIVE frame by left multiplication V_relative = M * V_tkframe 2. as a set of 3 Euler angles and axes that can be used to produce M 3. as a SPICE-style quaternion representing M." | [Frames Required Reading, TK Frames](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#TK%20Frames) |
| [F-10](domains/frame/requirements.yaml#L81) | It is necessary that each frame definition, if the frame definition states some rotation matrix, then it is not the case that the frame definition states some SPICE-style quaternion. | "This rotation data can be provided in any of three ways: 1. as a 3 by 3 matrix, M, that converts vectors from the TK frame to the RELATIVE frame by left multiplication V_relative = M * V_tkframe 2. as a set of 3 Euler angles and axes that can be used to produce M 3. as a SPICE-style quaternion representing M." | [Frames Required Reading, TK Frames](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#TK%20Frames) |
| [F-11](domains/frame/requirements.yaml#L84) | It is necessary that each frame definition, if the frame definition states some rotation matrix, then it is not the case that the frame definition states some Euler angle. | "This rotation data can be provided in any of three ways: 1. as a 3 by 3 matrix, M, that converts vectors from the TK frame to the RELATIVE frame by left multiplication V_relative = M * V_tkframe 2. as a set of 3 Euler angles and axes that can be used to produce M 3. as a SPICE-style quaternion representing M." | [Frames Required Reading, TK Frames](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#TK%20Frames) |
| [F-12](domains/frame/requirements.yaml#L87) | It is necessary that each frame definition, if the frame definition states some SPICE-style quaternion, then it is not the case that the frame definition states some Euler angle. | "This rotation data can be provided in any of three ways: 1. as a 3 by 3 matrix, M, that converts vectors from the TK frame to the RELATIVE frame by left multiplication V_relative = M * V_tkframe 2. as a set of 3 Euler angles and axes that can be used to produce M 3. as a SPICE-style quaternion representing M." | [Frames Required Reading, TK Frames](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#TK%20Frames) |
| [F-13](domains/frame/requirements.yaml#L92) | It is necessary that each frame definition, if the frame definition states some Euler angle, then the frame definition states exactly 3 Euler angle. | "1. The values of the three Euler angles; 2. The axes about which the Euler rotations are performed; 3. The units associated with the three Euler angles." | [Frames Required Reading, Defining a TK Frame Using Euler Angles](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#Defining%20a%20TK%20Frame%20Using%20Euler%20Angles) |
| [F-14](domains/frame/requirements.yaml#L96) | It is necessary that each frame definition, each SPICE-style quaternion, if the frame definition states the SPICE-style quaternion, then the SPICE-style quaternion has unit length. | "The quaternion must be a unit quaternion." | [Frames Required Reading, Defining a TK Frame Using a SPICE-style Quaternion](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#Defining%20a%20TK%20Frame%20Using%20a%20SPICE-style%20Quaternion) |
| [F-15](domains/frame/requirements.yaml#L101) | It is necessary that ICRF is a realization of ICRS. | "The International Celestial Reference System defines coordinate axes ... The ICRF and later versions of it (ICRF1, etc.) are realizations of the ICRS." | [Frames Required Reading, ICRF vs J2000](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#ICRF%20vs%20J2000) |

## Known gaps

| ID | What the requirements do not state | Why |
|---|---|---|
| G-1 | The product of two engineering quaternions | NAIF gives the product formula for SPICE quaternions only. |
| G-2 | The factors between the seven angle units | Frames Required Reading names the units and gives no factors. |
| G-3 | The tolerance within which a matrix is accepted as a rotation | "Within a specified tolerance" is quoted; no value is. |
| G-4 | The algebraic properties of the quaternion product (C-7) | They are equations; they are quoted for the Lean definitions only. |
| G-5 | The order of the three Euler rotations (C-2, C-3) | It needs an ordered sequence, which the vocabulary does not have; it is quoted only. |
| G-6 | A definition for 57 of the 63 terms | The documents use these terms without defining them. |

## Questions for the reviewer

| ID | Question |
|---|---|
| X-1 | Is there a document NAIF would point to for the engineering quaternion product (G-1), or should it be derived from C-5 and C-6? |
| X-2 | The `qxq_c` page says "the quaternion product `quat1*quat1` represents the matrix product `m1*m2`". Q-13 and C-5 read it as `quat1*quat2`. Is that right? |
| X-3 | Rotations Required Reading knows one style of quaternion and does not name it. Its quaternion of a rotation, `(cos(w/2), sin(w/2) n)`, has the form `m2q_c` gives for the SPICE style, so Q-14 to Q-19 are stated of SPICE quaternions. Is that right? |
| X-4 | Are C-5 (`q1*q2` represents the matrix product `m1*m2`) and C-8 (`Q2*Q1` represents `R2(R1)`) one statement, the matrix of `R2(R1)` being `m2*m1`? |
| X-5 | The matrix in the example of "Defining a TK Frame Using a Matrix" (entries 0.4 and 0.6) does not have unit columns. Is it meant only to show the syntax? |
| X-6 | R-5 says every angle has exactly one unit, taking the seven units from Frames Required Reading, and R-6 says the angle of `[w]_i` is in radians. Is it right to treat the units of a TK frame's Euler angles as the units of angles in general? |
| X-7 | F-5 says no inertial frame is a fixed offset frame, from the frame classes. Is that so for every frame, or can a frame be defined both ways? |
| X-8 | Is "fixed offset frame" or "TK frame" the term NAIF prefers? The dictionary prefers the first and admits the second. Likewise "frame center" over "frame origin", and "coordinate system rotation" over "coordinate rotation". |
| X-9 | Q-15 says a rotation is represented by exactly two SPICE quaternions, from "there are two quaternions that represent each rotation". Is it right to read these as unit quaternions `q` and `-q`, and no others? |

## Review record

| Reviewer | Date | Commit reviewed | Items with findings | What was done |
|---|---|---|---|---|
| | | | | |
