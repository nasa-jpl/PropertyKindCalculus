# Contributing

## Examples and tests are explicit about every number

PropertyKindCalculus claims that types carry the meaning a reader would otherwise have to
infer. Its own examples and tests must not leave that inference to the reader. A bare
constant has no meaning of its own: the reader has to guess what it measures and against
which reference. So:

> **An example enters numbers only as named quantities of a root kind, and builds
> everything else with the public operations.**

* **The only numbers entered are measured inputs**: a power, a radial distance. Each is a
  named quantity of a root kind, declared with its type.
* **No value is computed by hand.** A derived value (30 dBm, ln 100) is a theorem about a
  term built with the public API, never a literal with a comment beside it.

### The worked case: levels

A level is a number read against a reference, and the relation between the two is what
[issue #164](https://github.com/nasa-jpl/PropertyKindCalculus/issues/164) is about. The
infinite-wire tests in
[`ForPhysLib/Electromagnetism/Current/InfiniteWire/`](ForPhysLib/Electromagnetism/Current/InfiniteWire/)
follow the rule:

```lean
-- Radial distances, with magnitudes in metres: the only numbers entered.
noncomputable def centimetre : Quantity radialDistance ℝ := ⟨1 / 100⟩
noncomputable def metre      : Quantity radialDistance ℝ := ⟨1⟩
noncomputable def tenMetres  : Quantity radialDistance ℝ := ⟨10⟩

-- A level is built from a reference and a quantity; its value is a theorem.
theorem wireLevel_metre_reCentimetre :
    (wireLevel reCentimetre centimetre metre).magnitude = Real.log 100
```

* A level is built with `LevelKind.ofRoot` from the reference and the quantity.
* A change of reference is the new reference read as a level re the old one
  (`LevelKind.ofRoot_shift`), not a number.
* A tolerance is a typed gain. A gain has no reference, so entering a gain as a typed
  quantity is fine.
* Interval membership is a named predicate (`IccQ.Mem`), not two inline inequalities.

### What the build checks, and what review checks

A linter checks one part of the rule in every example and test (`examples/`, `tests/`,
`ForPhysLib/`): a quantity of a level kind built from a numeral, such as
`(⟨30⟩ : Quantity dBm.toKind Int)`, is a build error. It is described in
[`TOOLS.md` §8](TOOLS.md#8-the-level-literal-lint).

The linter cannot judge a name, a comment, the unit stated in a doc comment, or whether an
expected value was computed by hand. Review covers those.

A file that cannot follow the rule says so and says why. An experiment on an upstream
definition that takes bare reals is the usual case.

Instructions for coding agents are in [`AGENTS.md`](AGENTS.md).
