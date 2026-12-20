# NAIF terminology and requirements for frames, rotations and quaternions

This directory states what the frame model of PropertyKindCalculus is required to mean, before
any Lean is written for it. It holds three terminology dictionaries built from documents of JPL's
Navigation and Ancillary Information Facility (NAIF), and requirements written in SBVR Structured
English over the terms of those dictionaries. Requirement R20 of the catalogue
(`requirements/PropertyKindCalculus/Requirements/Catalogue.lean`) refers to them. The design issue
is #143; this directory covers its stage 1, fixed rotations between frames.

A requirement here is a sentence a reviewer can check against a passage of a NAIF document, without
reading a proof. That is its purpose: a formalization can be consistent and pass every check and
still be about the wrong thing, and a proof cannot show that.

## What is here

| Dictionary | Source documents | Entries | Entries with a quoted definition | Requirements |
|---|---|---|---|---|
| [`rotation`](domains/rotation/) | [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html), [CSPICE rotate_c: Generate a rotation matrix](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/rotate_c.html), [CSPICE eul2m_c: Euler angles to matrix](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/eul2m_c.html), [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) | 33 | 2 | [14](domains/rotation/requirements.md) |
| [`quaternion`](domains/quaternion/) | [CSPICE q2m_c: Quaternion to matrix](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/q2m_c.html), [CSPICE m2q_c: Matrix to quaternion](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/m2q_c.html), [CSPICE qxq_c: Quaternion times quaternion](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/qxq_c.html), [Rotations Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/rotation.html) | 12 | 1 | [19](domains/quaternion/requirements.md) |
| [`frame`](domains/frame/) | [Frames Required Reading](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html) | 18 | 3 | [15](domains/frame/requirements.md) |

Each dictionary directory holds:

| File | Content | Written by |
|---|---|---|
| `source/`, `text/` | The NAIF documents as plain text | NAIF; converted from the HTML pages |
| `corpus.json` | Title, issuer, URL, date and SHA-256 of each document | `dictionary extract`, with the URL and title added |
| `candidates.json` | Proposed terms, each designation and relation with the words quoted from a document | An assistant, through `terminology-mcp` |
| `decisions.json` | The decision on each candidate, and the entry as decided | Draft by an assistant; the curator's review is pending |
| `dictionary.json` | Name, IRI and version of the dictionary | `dictionary init` |
| `vocabulary.yaml` | The dictionary as an SBVR vocabulary | `dictionary emit` |
| `requirements.yaml` | Verb concepts and requirements, each with its NAIF section and the passage quoted above it | By hand |
| `requirements.md` | The vocabulary and requirements as `sbvr-check` reads them | `sbvr-check render` |

The requirement files form a chain: `quaternion` imports `rotation`, and `frame` imports
`quaternion`. A term is defined in one dictionary only. "Rotation matrix" is an entry of the
rotation dictionary, and the quaternion requirements use that entry.

## The tools

Two tools were applied, both written in Lean 4 (toolchain `leanprover/lean4:v4.36.0`) and both in
repositories of the Open-MBEE organization on GitHub that are not public yet. So this directory
holds the results of applying them, and the repository's CI does not run them.

| Tool | Repository and version | What it is |
|---|---|---|
| `dictionary` | `Open-MBEE/terminology.lean`, version 0.9.0, commit `e7a8bb2` | A command-line program that keeps a terminology dictionary in a directory: the documents, the proposed terms with their quotations, the decisions on them, and the vocabulary generated from the decisions |
| `terminology-mcp` | the same | A server through which an AI assistant reads the documents of a dictionary and proposes terms. It writes `candidates.json` and never a decision |
| `sbvr-check` | `Open-MBEE/SBVR.lean`, commit `3f73f5e` | A command-line program that checks vocabularies and rules written after the OMG standard Semantics of Business Vocabulary and Business Rules (SBVR), and reads sentences of SBVR Structured English against a vocabulary |

The commands applied, in order:

| Command | What it does | Reads | Writes |
|---|---|---|---|
| `dictionary init DIR FILE...` | Starts a dictionary | The document files | `source/`, and empty `corpus.json`, `dictionary.json`, `candidates.json`, `decisions.json` |
| `dictionary extract DIR` | Reads the text of each document and records its SHA-256 | `source/` | `text/`, `corpus.json` |
| `terminology-mcp`, tools `passage` and `find` | Give the assistant the text of a document, and the places where a phrase occurs | `text/` | nothing |
| `terminology-mcp`, tool `propose` | Records a proposed term (a candidate). Refuses it unless each quotation occurs in the document it names | `text/` | `candidates.json` |
| `dictionary check DIR` | Reports what the dictionary lacks: a quotation that is not in its document, two preferred terms for one concept, an entry with no definition that is not marked as undefined, and others. Exit status 1 when it reports anything | all files of `DIR` | nothing |
| `dictionary emit DIR` | Writes the decided entries as an SBVR vocabulary | `decisions.json` | `vocabulary.yaml` |
| `sbvr-check FILE.yaml` | Checks a requirement file: that every concept it uses is defined once, that every rule reads against the vocabulary, and that each vocabulary keeps the meaning of the ones it imports | `requirements.yaml`, the imported `vocabulary.yaml` | nothing |
| `sbvr-check propose FILE.yaml VOCABULARY SENTENCE` | Reads one sentence of Structured English against a vocabulary. Accepts it and prints it back in normal form, or says which word has no term | the same | nothing |
| `sbvr-check render FILE.yaml VOCABULARY` | Writes the vocabulary and its rules as Markdown | the same | `requirements.md` |

One step used neither tool: each NAIF page was converted from HTML to plain text by removing the
markup, with a short Python script that is not part of this repository.

## Sources

There are two kinds of source document.

- **Required Reading.** NAIF publishes these for the CSPICE Toolkit at
  <https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/>. Rotations and Frames Required Reading
  are used here. Frames Required Reading is in the corpus of two dictionaries, `frame` and
  `rotation`, because it is the document that names the angle units. Rotations Required Reading
  is in the corpus of `rotation` and of `quaternion`, because its sections on quaternions state
  the conjugate, the two quaternions of a rotation and the product as a composition of rotations.
- **Documents that state algebraic properties.** Required Reading does not state all of them.
  The two styles of quaternion, the conversion between them and the product formula are in the
  function pages `m2q_c`, `q2m_c` and `qxq_c`. The elementary rotation matrices and the order of
  Euler rotations are in `rotate_c` and `eul2m_c`.

A document from outside NAIF, for example on quaternion algebra, is added to a dictionary's corpus
in the same way, with its own URL and hash. None has been added yet.

Scope of issue #143 by stage. Only the stage 1 documents have been read for this directory; the
other rows are a proposal to confirm when each stage starts.

| Stage | Required Reading |
|---|---|
| 1. Fixed rotations | `rotation`, `frames` |
| 2. Clocks, epochs, time-dependent frames | `time`, `sclk`, `ck`, `pck`, `frames`, `kernel`, `naif_ids` |
| 3. States | `rotation`, `frames`, `spk` |
| 4. Centers | `spk`, `abcorr`, `naif_ids`, `frames` |
| 5. Interchange with NAIF kernels | `kernel`, `frames` |

## How the dictionaries were built

1. Each NAIF page was saved and converted to plain text, and `dictionary extract` recorded its
   hash in `corpus.json`.
2. Terms were proposed as candidates. The tool refuses a candidate unless every designation and
   every relation quotes words that occur in the named document.
3. A decision was drafted for each candidate: its preferred term, its admitted synonyms, and its
   definition or the statement that the documents do not define it.
4. `dictionary check` reported no findings for each dictionary, and `dictionary emit` wrote
   `vocabulary.yaml`.

Choices made in step 3:

- **Terms that are not a prefix or suffix of another term.** The entry is "coordinate system
  rotation", beside "vector rotation"; "coordinate axis", beside "rotation axis"; "rotation
  matrix", beside "rotation".
- **Two quaternion entries.** "SPICE quaternion" and "engineering quaternion" are separate
  entries, and "quaternion" is their superordinate. NAIF says the styles differ in element order,
  multiplication formula and association with rotation matrices.
- **A reference system is not a reference frame.** The ICRS is an individual reference system and
  the ICRF an individual reference frame that realizes it.
- **Two names for one concept.** Frames Required Reading says "SPICE-style quaternion" and `m2q_c`
  says "SPICE quaternion". The frame requirements admit the first as a synonym of the second.

## How the requirements were written

Each requirement restates one passage. The passage is quoted in a comment above the requirement and
its `source` names the document and section. Every sentence was accepted by `sbvr-check propose`
against the vocabulary, which means each word in it is a term of a dictionary, a verb concept of the
requirement file, or a keyword of Structured English.

Structured English states relations between concepts. It does not state an equation. So a
requirement such as "the SPICE quaternion product represents the matrix product" is stated over the
verb concepts "is the SPICE quaternion product of" and "is the matrix product of", and the formulas
for those two products are left to Lean definitions that cite the same passage.

| NAIF document and section | Dictionary | Requirements |
|---|---|---|
| Rotations Required Reading, Notation | `rotation` | `coordinate-rotation-has-one-axis`, `coordinate-rotation-has-one-angle`, `counterclockwise-is-positive`, `coordinate-rotation-angle-in-radians` |
| Rotations Required Reading, A word of warning | `rotation` | `coordinate-rotation-is-not-vector-rotation` |
| Rotations Required Reading, Notation; Frames Required Reading, Defining a TK Frame Using Euler Angles | `rotation` | `angle-has-one-unit` |
| Rotations Required Reading, Definition of rotation and orthogonal matrix | `rotation` | `rotation-matrix-is-orthogonal`, `rotation-matrix-represents-a-rotation` |
| Rotations Required Reading, Validating a rotation matrix | `rotation` | `rotation-matrix-has-determinant-one`, `rotation-matrix-is-right-handed` |
| Rotations Required Reading, Inverses of rotation matrices | `rotation` | `transpose-of-rotation-matrix` |
| Rotations Required Reading, Composition of rotations | `rotation` | `product-of-rotation-matrices`, `two-rotations-have-one-composition` |
| eul2m_c, Detailed_Output | `rotation` | `euler-angle-has-one-axis` |
| m2q_c, Particulars, Quaternion Styles | `quaternion` | `spice-quaternion-is-of-spice-style`, `engineering-quaternion-is-of-engineering-style`, `one-style-per-quaternion`, `spice-quaternion-is-not-engineering-quaternion` |
| m2q_c, Particulars, SPICE Quaternion Multiplication Formula | `quaternion` | `quaternion-has-one-scalar-part`, `quaternion-has-one-vector-part` |
| m2q_c, Particulars | `quaternion` | `unit-quaternion-has-unit-length` |
| m2q_c, Particulars, Associating SPICE Quaternions with Rotation Matrices | `quaternion` | `representing-spice-quaternion-has-unit-length` |
| q2m_c, Particulars | `quaternion` | `unit-spice-quaternion-represents-one-matrix` |
| m2q_c, Particulars, Relationship between SPICE and Engineering Quaternions | `quaternion` | `negative-represents-the-same-matrix`, `engineering-quaternion-has-one-equivalent`, `equivalent-quaternions-represent-the-same-matrix` |
| qxq_c, Particulars | `quaternion` | `quaternion-product-represents-matrix-product` |
| Rotations Required Reading, Definitions | `quaternion` | `quaternion-has-one-conjugate`, `unit-quaternion-represents-one-rotation`, `quaternion-product-represents-composition` |
| Rotations Required Reading, q2m_c and m2q_c are approximate inverses of each other; Rotations Required Reading, Quaternions | `quaternion` | `rotation-has-two-quaternions` |
| Rotations Required Reading, Quaternions | `quaternion` | `quaternion-of-rotation-has-unit-length` |
| Rotations Required Reading, Formation of a rotation matrix from a quaternion | `quaternion` | `quaternion-of-rotation-represents-its-matrix` |
| Frames Required Reading, Specifying a New Frame | `frame` | `frame-has-one-name`, `frame-has-one-id-code`, `frame-has-one-class`, `frame-has-one-center` |
| Frames Required Reading, Frame Classes | `frame` | `inertial-frame-is-not-fixed-offset-frame` |
| Frames Required Reading, TK Frames | `frame` | `fixed-offset-frame-has-one-relative-frame`, `fixed-offset-frame-has-one-definition`, `one-matrix-from-tk-frame-to-relative-frame`, `definition-states-one-of-three-forms`, `matrix-form-excludes-quaternion-form`, `matrix-form-excludes-angle-form`, `quaternion-form-excludes-angle-form` |
| Frames Required Reading, Defining a TK Frame Using Euler Angles | `frame` | `angle-form-states-three-angles` |
| Frames Required Reading, Defining a TK Frame Using a SPICE-style Quaternion | `frame` | `stated-quaternion-has-unit-length` |
| Frames Required Reading, ICRF vs J2000 | `frame` | `icrf-realizes-icrs` |

## Work packages

The Lean work for stage 1 is divided along the requirement domains. A package is a set of
requirements and the Lean names that discharge them. A package depends on another when one of its
requirements uses a term or a verb concept that the other defines; the table and the graph below
were read from the requirement files, not assumed.

The rotation domain is split in two, because the quaternion requirements use only its matrix half.

```mermaid
graph TD
  A["A. Rotation matrices"]
  B["B. Coordinate rotations and angles"]
  C["C. Quaternions"]
  D["D. Fixed offset frames"]
  A --> B
  A --> C
  A --> D
  B --> D
  C --> D
```

An arrow points from a package to one that depends on it.

| Package | Requirements | Takes from another package | Lean names |
|---|---|---|---|
| A. Rotation matrices | `rotation`: `rotation-matrix-is-orthogonal`, `rotation-matrix-has-determinant-one`, `rotation-matrix-is-right-handed`, `transpose-of-rotation-matrix`, `product-of-rotation-matrices`, `two-rotations-have-one-composition`, `rotation-matrix-represents-a-rotation` | nothing | `RotationMatrix` |
| B. Coordinate rotations and angles | `rotation`: `coordinate-rotation-has-one-axis`, `coordinate-rotation-has-one-angle`, `coordinate-rotation-is-not-vector-rotation`, `counterclockwise-is-positive`, `angle-has-one-unit`, `coordinate-rotation-angle-in-radians`, `euler-angle-has-one-axis` | A: "rotation matrix", for the matrix of a coordinate rotation | `CoordinateAxis`, `AngleUnit`, `PlaneAngle`, `CoordinateRotation`, `EulerAngles` |
| C. Quaternions | `quaternion`: all 19 | A: "rotation matrix", "is the matrix product of", "rotation", "is the composition of" | `SpiceQuaternion`, `EngineeringQuaternion` |
| D. Fixed offset frames | `frame`: all 15 | A: "rotation matrix". B: "Euler angle", with its angle unit. C: "SPICE quaternion", "has unit length" | `FixedOffsetSpec`, `FrameDefinition` |

Proposed order:

1. **A first.** It is small and everything else uses it. Its laws are algebraic and hold over any
   commutative ring, so it needs no sine or cosine.
2. **B and C next, independently of each other.** C needs only A: a quaternion maps to a rotation
   matrix by a polynomial in its elements. B needs sine and cosine, so its exact laws are over the
   reals and its computed ones need enclosures.
3. **D last.** It joins the three forms of a frame definition, and it is where the existing frame
   model (`Frame`, and the kernel of #138) is replaced.

Two remarks on scope:

- **Angle units are in B.** An angle is measured in exactly one angle unit, and the angle of a
  coordinate rotation in radians. "Angle unit" and its seven units are entries of the rotation
  dictionary, quoted from Frames Required Reading, which is therefore also in that dictionary's
  corpus. "radian" (Rotations Required Reading) and "RADIANS" (Frames Required Reading) are one
  entry.
- **A package is done** when each of its requirements is tagged on a Lean declaration that
  specifies or proves it, with the role annotations of `Requirements/Attributes.lean`, and the
  formulas quoted in its requirement file are Lean definitions citing the same passage.

## From terms to Lean names

The dictionaries record NAIF's terms as NAIF writes them. The Lean types that will carry these
concepts need names too, and the names below are proposed for them. None of these types exists on
`main` yet, so this table is guidance for the pull requests that add them and can still change.

The policy for a Lean name: it is not a proper prefix or a proper suffix of another name. A bare
`Rotation` would become a suffix of `VectorRotation` the day that type is added, and a reader or a
search for one would then find the other. NAIF's own terms do not follow this policy ("rotation"
and "rotation matrix", "angle" and "rotation angle" are all entries), so a Lean name is the
qualified form of the term where the term alone would break it.

| Dictionary term | Proposed Lean name | Not chosen, and why |
|---|---|---|
| coordinate axis | `CoordinateAxis` | `Axis`: a suffix of a later `RotationAxis`, which is another entry |
| angle unit | `AngleUnit` | |
| angle, with its angle unit | `PlaneAngle` | `Angle`: a suffix of `PlaneAngle` and a prefix of `AngleUnit` |
| coordinate system rotation | `CoordinateRotation` | `FrameRotation`: see the rotation matrix row |
| vector rotation | `VectorRotation`, not in stage 1 | |
| Euler angle, three in order | `EulerAngles` | |
| rotation matrix | `RotationMatrix` | `Rotation`: a suffix of `VectorRotation` and `CoordinateRotation`. `MatrixRotation`: not a NAIF term, and it reads as the rotation of a matrix, which NAIF also has ("Rotating a matrix about a coordinate axis"). `FrameRotation`: reads as the rotation of a frame, which is what `CoordinateRotation` means |
| SPICE quaternion | `SpiceQuaternion` | `Quaternion`: Mathlib has it, and the bare name hides the style |
| engineering quaternion | `EngineeringQuaternion` | |
| frame definition | `FrameDefinition` | |
| the form a frame definition states: matrix, Euler angles or SPICE quaternion | `FixedOffsetSpec` | NAIF's keyword is `TKFRAME_<frame>_SPEC`; no dictionary entry yet |

Two further conventions for these types:

- **Named fields for a quaternion**: `scalar`, `vector1`, `vector2`, `vector3`. The order of the
  elements is the first of the three differences NAIF names between the styles. With named fields
  the order exists only where a quaternion is read from or written to a list.
- **A convention is in a type, never in a comment.** The two quaternion styles are two types, and
  the sense of a rotation is in `CoordinateRotation` against `VectorRotation`.

## Which matrix converts vectors? A check for package D

[TK Frames](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/frames.html#TK%20Frames)
specifies one matrix from the TK frame to its relative frame, supplied in three
ways. In the 48 rules, only `one-matrix-from-tk-frame-to-relative-frame` uses
`convertsVectors`. Two readers can each choose exactly one rotation matrix
and disagree on which one. A quarter turn about +Y and its inverse send +X
to opposite ends of the Z axis. Holding the stated definition fixed does
not distinguish these choices in the written rules.

Proposed requirement for review. For each fixed offset frame and its relative
frame, **the matrix supplied by the definition converts vectors from the former
to the latter**. The following table gives the three cases.

| Form | Which matrix the conversion must use |
|---|---|
| MATRIX | The rotation matrix stated in the definition. |
| QUATERNION | The rotation matrix represented by the stated unit SPICE quaternion. |
| ANGLES | The product of the three coordinate rotations in the order of the angle–axis slots, after unit conversion. |

The [Lean probe](../../tests/PropertyKindCalculus/Tests/Core/TKConversion.lean)
proves that each case is needed if the corresponding form occurs and there are
two possible matrices. With the decoders fixed, the applicable cases suffice
for all readers to agree. The minimum counts one obligation per form. It says
nothing about the shortest wording. The probe also proves why the ANGLES case
needs more than an unordered collection. It assumes well-formed records and
leaves the decoding formulas to packages B and C. This proposal leaves the
48 Structured English rules and their review identifiers unchanged.

## What these requirements do not yet state

- **Formulas.** The entries of `[w]_i`, the matrix of a quaternion, the quaternion product and the
  conversion `(q0, q1, q2, q3)` to `(q3, -q0, -q1, -q2)` are quoted in comments and are not
  requirements, for the reason given above.
- **Order of Euler rotations.** `M = [angle_1]_axis_1 [angle_2]_axis_2 [angle_3]_axis_3` needs an
  ordered sequence, which the vocabulary does not have.
- **Angle units.** The seven units are entries. No requirement states how one converts to another;
  Frames Required Reading names the units and does not give the factors.
- **Engineering quaternion product.** NAIF gives the product formula for SPICE quaternions only.
  A requirement on the engineering product needs another source.
- **Properties of the quaternion product.** That it is associative and not commutative, that the
  conjugate of a product is the product of the conjugates in the opposite order, that a
  quaternion times its conjugate is the square of its norm, and the products of `i`, `j` and `k`
  are equations of Rotations Required Reading, "Quaternion arithmetic". They are quoted for the
  Lean definitions and are not requirements.
- **Style of the quaternions of Rotations Required Reading.** That document knows one style and
  does not name it. Its quaternion of a rotation has the form `m2q_c` gives for the SPICE style,
  so the requirements drawn from it are stated of SPICE quaternions. This is a reading, not a
  quotation.
- **Numerical tolerance.** "Within a specified tolerance" is quoted and the tolerance is not
  stated.
- **Requirements that are not NAIF's.** That a record carries its frame definitions and that a
  read checks them is a requirement of PropertyKindCalculus, not a restatement of NAIF, so it is
  not in this directory.

## Open points for review

- **Curation.** `decisions.json` is a draft. `terminology.lean` reserves decisions to a person.
- **Definitions.** Of 63 entries, 6 have a definition quoted from a document. The others are
  recorded as not defined in the corpus, which is a first pass and not a finding about NAIF.
- **A misprint in a source.** `qxq_c` prints "the quaternion product quat1*quat1 represents the
  matrix product m1*m2". The requirement reads it as `quat1*quat2`.
- **An example that is not a rotation.** The matrix in "Defining a TK Frame Using a Matrix" has
  entries 0.4 and 0.6, so its columns do not have unit length. It illustrates the syntax of a
  frame kernel and is not used as a numerical example here.
- **Run records.** The provenance records the tools wrote under `runs/` are not committed, because
  they contain paths of the machine the tools ran on.
