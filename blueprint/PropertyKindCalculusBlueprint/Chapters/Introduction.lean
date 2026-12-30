import Verso
import VersoManual
import VersoBlueprint
-- The closing paragraph cites Dybkær and Flater, so the chapter imports the blueprint's
-- `References`.
import PropertyKindCalculusBlueprint.References

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Introduction: the calculus in two pages" =>
%%%
tag := "introduction"
%%%

_For a reader who knows first-year physics and a little programming. No Lean required._

> *The meaningfulness criteria.*

  - Nothing meaningless is permitted.

  - Nothing meaningful is forbidden.

  The sources — the SI, ISO/IEC 80000, Dybkær's ontology on property — decide what is
  meaningful.

The two criteria, and the sentence that names their authority, say what the rest of this
document is for. The first criterion asks that an
operation with no physical meaning be rejected. The second asks that an operation the
science needs can still be written; if it cannot, authors fall back to bare numbers for
that step, and the checks stop exactly where they are needed. The last sentence says who decides:
each permitted operation traces to a statement in a cited standard or reference, and
where those are silent, the silence is recorded as an assumption someone states by name.

The word _meaningful_ is Dybkær's {Manual.citep dybkaer_ontology_on_property}[]. A result
computed from numerical values "has to be referred back to their kind-of-property to be
meaningful" (§9.3); the differences of ordinal properties "cannot be compared
meaningfully" (§12.5); and division and multiplication complete "the full set of
meaningful basic algebraic operations" for rational properties (§12.7). He builds on
Stevens's permissible operations (§12.2) and states no criteria of his own. The two
above are what this calculus requires of itself, in his sense of the word, applied beyond
the scale to the kind, the object, and extensivity.

# The problem: units and dimensions are not enough

In physics class you check a formula by *dimensional analysis*: every quantity has a
dimension built from mass $`M`, length $`L`, time $`T`, and so on, and both sides of an
equation must have the same one. Adding meters to seconds is caught.

But this check lets real mistakes through, because different physical things share a
dimension:

:::table +header
*
  * Quantity A
  * Quantity B
  * Shared dimension
*
  * torque
  * energy
  * $`M L^2 T^{-2}`
*
  * absorbed dose (gray)
  * dose equivalent (sievert)
  * $`L^2 T^{-2}`
*
  * width of a box
  * height of a box
  * $`L`
*
  * plane angle
  * a ratio of two lengths
  * $`1` (dimensionless)
:::

"Torque + energy" passes dimensional analysis and is still nonsense. So does "the mass of
this satellite + the mass of that one" when a formula needs the mass of one body. This is
the first criterion failing: with dimensions alone, something meaningless
is permitted.

*PKC is a set of rules, checked by a computer, that catches these mistakes.* It tracks
what kind of thing each number measures, not only its dimension.

# The four ingredients

1. *Kind of property.* A name for "what is being measured": length, width, mass, torque,
   blood type. Written $`k`. Kinds are the central objects of the calculus.
2. *Scale.* Every kind has one of four scales, which says which operations make sense on
   its values (next section).
3. *Quantity.* A number together with its kind. Write $`x : Q_k` for "$`x` is a quantity
   of kind $`k`". The kind lives in the _type_ of $`x`, the way `int` and `string` are
   types in a program.
4. *Specialization.* Kinds form a hierarchy: width $`\sqsubseteq` length, height
   $`\sqsubseteq` length. Two kinds are _comparable_ when they share an ancestor.

A kind of property whose values have a size (a magnitude) is called a *kind of quantity*.
Blood type is a kind of property but not a kind of quantity. That is why the name says
"property": quantities are the special case.

# Rule one: the scale decides which operators exist

:::table +header
*
  * Scale
  * Allowed operations
  * Example
*
  * nominal
  * $`=,\ \neq`
  * blood type
*
  * ordinal
  * also $`<,\ >`
  * Mohs hardness
*
  * interval
  * also $`+,\ -`
  * Celsius temperature
*
  * ratio
  * also $`\times,\ \div`
  * mass, length
:::

Each scale allows everything the one above it allows. So "20 °C is twice as hot as 10 °C"
is rejected (interval scale: no ratios), and so is "the average blood type".

# Rule two: adding needs the same kind

$$`x : Q_k,\quad y : Q_k \;\Longrightarrow\; x + y : Q_k \qquad (k \text{ of interval or ratio scale})`

If $`x` is a width and $`y` is a height, $`x + y` is a type error, like adding a string to
an integer. To add them you must first say, explicitly, that you are treating both as
lengths, which the hierarchy allows. This is the second criterion at work:
the meaningful sum is not forbidden, it is written with its justification.

# Rule three: multiplying needs a permitted product

Dimensional analysis treats multiplication as always allowed: just add the exponents. PKC
does not. A model lists the products it accepts as triples $`a \times b = c`:

- force $`\times` length $`=` energy
- torque $`\times` plane angle $`=` energy

Anything not on the list is an error. Division is the same list read backward:
$`a \times b = c` exactly when $`c \div b = a`.

Dimensions are still there, as a consistency check. Let $`\dim(k)` be the dimension of
kind $`k`. Every listed product must satisfy

$$`\dim(c) = \dim(a)\cdot\dim(b).`

So $`\dim` is a map that _forgets_ the kind and keeps the dimension, and it respects
multiplication. Matching dimensions are *necessary but not sufficient*: PKC proves that
torque $`\times` angle $`=` energy is accepted, that
$`\dim(\text{torque}) = \dim(\text{energy})`, and that torque $`\neq` energy as kinds, all
at once.

# Three more rules, briefly

- *Same object.* A quantity can also record _whose_ property it is. The mass of satellite
  A times the acceleration of satellite B is rejected.
- *Extensive or intensive.* Mass is _extensive_: the mass of a whole is the sum of the
  masses of its parts. Temperature is _intensive_: it does not add. PKC records which is
  which, so it knows when summing over parts is sound.
- *Units.* A unit is one quantity of a kind chosen as the reference, so
  $`\text{quantity} = \text{number} \times \text{unit}`. Only interval and ratio kinds
  have units, and conversion is only possible between units of the same kind.

# Why a proof assistant?

PKC is written in *Lean 4*, a programming language that is also a proof checker. This
buys three things:

- The rules above are *theorems*, not conventions. For example, "a richer scale allows
  every operation a poorer one does" is proved once and checked by the machine.
- A model that breaks a rule *does not compile*. The error shows up before any code runs,
  and at run time a quantity is stored as just its number, so the checking is free.
- An assumption that is neither proved nor checked on the data must be *stated by name*,
  with its reason. The assumptions a result rests on are then a list the machine can
  print, not something a reader has to notice.

Lean checks a model against the sources it cites. It does not decide whether those sources
are true of the world; that remains a matter of measurement.

# Reading the rest of this document

The rest of this document is long because it builds a lot on top of this core. Everything
else is one of:

- *Catalogs*: the kinds and units of the ISO/IEC 80000 standards, written with the rules
  above.
- *Uncertainty*: attaching measurement uncertainty to quantities.
- *Code generation*: turning a checked model into C, CUDA, or Julia code.
- *Interchange*: reading and writing models in SysML v2, an engineering modeling language.
- *Provenance and audits*: reports of where each number in a computation got its kind.

The kinds and scales are Dybkær's {Manual.citep dybkaer_ontology_on_property}[]; tracking
kinds through multiplication follows Flater
{Manual.citep flater_architecture_for_software_assisted_quantity_calculus}[].
