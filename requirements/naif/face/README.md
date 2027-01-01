# NAIF frames: the assurance case of stage 1

This folder holds an assurance case for the NAIF case study. An assurance case is an argument,
drawn as a graph, that a claim holds: the claim at the top, the evidence at the bottom, and
between them the steps of the argument and the doubts that are still open.

The claim argued here is that the frame model of PropertyKindCalculus means what the documents of
NAIF (NASA's Navigation and Ancillary Information Facility, the authors of the SPICE toolkit)
state about fixed rotations between reference frames. **The case does not conclude that the claim
holds.** It records what supports the claim today and what still stands against it.

## Terms used below

| Term | Meaning |
|---|---|
| FACE | Formal Assurance Case Evaluation: a method that gives each node of an assurance case a truth value computed from the nodes below it |
| facex | A Visual Studio Code extension that draws and edits an assurance case on a canvas |
| facex case | A folder that facex opens: the files listed under "Files" |
| `face.lean` | The repository `Open-MBEE/face.lean`: FACE written in Lean 4, a programming language and proof checker |
| `face-eval` | A command-line program of `face.lean` that reads a facex case and prints the result of its analyses |
| SBVR | Semantics of Business Vocabulary and Business Rules, a standard of the Object Management Group. Its Structured English is a restricted English in which every word is a term of a vocabulary or a keyword |
| terminology dictionary | The terms of a domain, each with the words of the source document that support it. The three of this case study are in [`../domains/`](../domains/) |
| defeater | A node that states a doubt about a step of the argument. While it stands, the step does not hold |
| binding | A record that a node of the case means one named statement in a file |

## What the case says

The case has 29 nodes. The top claim is argued over the three stages of the case study.

| Stage | Claim | Supported today by | Still open |
|---|---|---|---|
| Terms | Each term of the three terminology dictionaries is a term of a NAIF document, in NAIF's sense | Every entry quotes words that occur in a NAIF document; `dictionary check` reported no finding | Defeater: the decisions on the terms are a draft that no curator has reviewed. Defeater: 57 of the 63 entries have no definition quoted from a document |
| Requirements | Each of the 48 requirements restates a passage of a NAIF document | Every requirement names and quotes its passage; `sbvr-check` accepts the three requirement files | Defeater: NAIF's experts have not reviewed the terms and the requirements. Two assumptions: the style of the quaternions of Rotations Required Reading, and a misprint read in `qxq_c` |
| Lean model | The Lean frame model satisfies the 48 requirements | Nothing yet | Defeater: no Lean declaration specifies or proves a requirement. Eight requirement nodes, two of each work package A to D, stand for the 48 and have no evidence below them |

The supporting facts and the open points are those of [`../README.md`](../README.md). When a
review is recorded or a Lean definition is written, the matching defeater is the node to revise.

The eight requirement nodes are bound to SBVR statements. Each statement is the sentence of the
requirement with the same identifier in `../domains/<domain>/requirements.yaml`, and it is read
against the vocabulary of the frame requirements, which includes the other two.

## Files

| File | Content | Written by |
|---|---|---|
| `manifest.yaml` | The name of the case and the list of its formalizations (here one, `sbvr`) | facex |
| `ac_graph.yaml` | The nodes and the edges | facex |
| `ac_layout.yaml` | The position of each node on the canvas | facex |
| `ac_sbvr.yaml` | The bindings: which node means which statement | facex |
| `sbvr/chain.yaml` | The vocabulary of the case. It defines no term: it imports `../../domains/frame/requirements.yaml` | by hand |
| `sbvr/statements.yaml` | The eight bound statements, by identifier | copied from the requirement files |
| `ac_sbvr.formulations.yaml` | Each bound statement as `face-eval` read it: its logical form and the concepts it uses | `face-eval --formulations` |

The import of `sbvr/chain.yaml` reaches outside this folder. `face-eval` follows it. Whether the
facex canvas accepts a bound file that imports from outside the case folder has not been checked.

## Loading the case

### With `face-eval`

`face.lean` is built once. It needs `git` and `elan`, the installer of Lean, which fetches the
version of Lean the repository names. The first build downloads a prebuilt mathematics library and
takes several minutes.

```sh
git clone https://github.com/Open-MBEE/face.lean
cd face.lean
lake exe cache get
lake build face-eval
```

Then, from the root of a clone of PropertyKindCalculus, with `FACE` standing for the path of the
`face.lean` clone:

```sh
# Evaluate the case: prints a YAML document with the result of each analysis.
$FACE/.lake/build/bin/face-eval requirements/naif/face

# Check that ac_sbvr.formulations.yaml is what the bound statements read as today.
$FACE/.lake/build/bin/face-eval --formulations requirements/naif/face --check

# Write ac_sbvr.formulations.yaml again, after a statement or a binding changed.
$FACE/.lake/build/bin/face-eval --formulations requirements/naif/face
```

What to expect from the first command:

- `consistent: true`: the graph has no contradiction.
- `support:` is `false` for the four claims and the eight requirements, and `true` for the
  evidence, the assumptions and the four defeaters. The defeaters stand, so no claim is supported.
- `propositional:` is `unknown` for the claims and the requirements.

The second command prints `current (8 statement(s), 8 linked, 0 refused)` and exits with status 0. A
statement is refused when a word of it is not a term of the vocabulary.

The propositional analysis takes a time that grows exponentially with the number of nodes. On
this case of 29 nodes the evaluation takes about one second. Keep the case near this size.

### On the facex canvas

Install the [facex](https://github.com/Open-MBEE/facex) extension in Visual Studio Code, open this folder (`requirements/naif/face`),
then open the case on the canvas of facex. The graph is
drawn from `ac_graph.yaml` and `ac_layout.yaml`. This case was written through the tools of the
extension and read with `face-eval`; it has not been opened on the canvas.

## Editing the case

Edit the graph on the facex canvas or through the tools of the facex extension, not by hand in the
`ac_*.yaml` files: the extension keeps the identifiers, the edges and the layout consistent. To
bind a further requirement, copy its sentence under its identifier into `sbvr/statements.yaml`,
bind the node to that identifier, and write the formulations again with the third command above.
