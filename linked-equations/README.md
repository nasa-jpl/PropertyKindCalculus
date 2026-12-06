# Linked equations

`LinkedEquations.lean` is a standalone Verso extension for build-checked equation and inline-math
symbols. A document supplies its own resolver; this package does not depend on the application
whose document it checks.

## Binding rules

`:::equation` and `{m}` math use the same symbol matcher and binding syntax. Resolver-backed
targets include `plane`, `api`, `kind`, and `ref`; local targets include `bound`, `index`, and
`def`. `oneOf` checks every resolver-provided alternative and renders each link in a display
where-list, but inline math rejects it with the diagnostic
`inline: '<key>' has several targets here; bind the one this sentence means`.

Use `bound` only for variables bound by a supported sum, product, min, max, argmin, set builder,
or `\forall`; `index` only when every occurrence is inside `[...]` or a subscript; and `def` only
when a line defines the symbol with `=`. A symbol must link to a checked target, not an unchecked
prose stand-in.

An equation makes its bindings visible after the block in the current section. Subsections inherit
parent bindings, siblings do not, and later bindings shadow earlier ones. `:::symbols` introduces
resolver-backed bindings without visible output and accepts `eq <tag>` to link a key to the equation
in the tagged section that binds it. `ref` is rejected in `:::symbols` because a prose label is not
a checked declaration; local `bound`, `index`, and `def` bindings must come from an equation so
inline references can link to its where-list.

Standalone `\mathrm{word}` groups are symbol tokens except for the unit labels `m`, `cm`, `km`,
`s`, `Hz`, `MHz`, `GHz`, `dB`, `K`, `rad`, and `deg`. A group inside a matched composite key such
as `\rho_{\mathrm{target}}` remains covered by that binding.

The technical-reference generator audits unlinked inline math containing symbol tokens. A narrowly
scoped exemption records a chapter and exact TeX only for notation without a corresponding
declaration.

## Soil-moisture technical-reference binding map

This table records the document-specific binding choices; repeated keys are marked with their
occurrence count.

| Chapter | Original key(s) | Replacement or disposition |
|---|---|---|
| Appendix A — records and operations | `v`, `t` | Removed as standalone aliases; their notation occurs only as part of the exempt `\mathrm{m}_{vt}` span. |
| Appendix A — records and operations | `\nu` | Raw math; exact typography exemption below. |
| App C — Verification | `R` | `api Real`; here `\mathbb{R}` is the real-number carrier. |
| App D — Trust | `C`, `f`, `u`, `v`, `x` | Raw mathematical examples; exact spans below. |
| App D — Trust | `k` | `eq smm-glance-fit` (the fit-date index row). |
| App D — Trust | `K` | `api SoilMoisture.Algorithm.Modules.PipelineParams.fitDates` |
| App D — Trust | `L` | `api SoilMoisture.Algorithm.AvsCholeskyKinds.cholesky4Q` |
| App D — Trust | `w_\mathtt{a}` | `api SoilMoisture.Algorithm.AvsWeightedKinds.penTRQ` (the ridge-prior weight). |
| App D — Trust | `e_\mathtt{a}` | The two `G` formulas are raw under exact exemptions below; no named basis-vector declaration exists in the fit code. |
| Ch01 — Remote Sensing | `m`, `g` | Raw `m_g`; exact literature-notation exemption below. |
| Ch01 — Remote Sensing | `\mathtt{sm}` | The Stage 3 retrieval paragraph shadows the broader display binding with `plane 3 out sm`. |
| Ch01a — Glance | `V` | `def` row in the Stage 1g set-builder equation. |
| Ch01a — Glance | `G`, `v` | `api SoilMoisture.Kernel.GaussianBlur.gaussianKernel1D`, `api Float.isFinite`. |
| Ch01a — Glance | `i`, `j` | Removed from the Stage 1n prose; it now names the NDVI lookup planes without unbound array indices. |
| Ch01c — Stage-0g guide | `i` (2), `j` (2) | `eq smm-stage0g-guide-equations` |
| Ch02 — Dielectric | `C` | `kind SoilMoisture.Algorithm.Dielectric.Kinds.clayPctKind` |
| Ch02 — Dielectric | `f` | `kind SoilMoisture.Algorithm.Kinds.frequency` |
| Ch02 — Dielectric | `k` | `kind SoilMoisture.Algorithm.Dielectric.Kinds.kLossKind` |
| Ch02 — Dielectric | `n` | `kind SoilMoisture.Algorithm.Dielectric.Kinds.nIndexKind` |
| Ch02 — Dielectric | `m` | Raw `m_v`; exact literature-notation exemption below. |
| Ch02 — Dielectric | `\pi` | `api Real.pi` |
| Ch02 — Dielectric | `R` | `api SoilMoisture.Algorithm.Dielectric.Model.fresnelReflectivityCoreQ` |
| Ch02 — Dielectric | `v` | `kind SoilMoisture.Algorithm.Dielectric.Kinds.vertWavenumberImKind` |
| Ch02 — Dielectric | `\tau` | `kind SoilMoisture.Algorithm.Dielectric.Kinds.relaxTimeKind` |
| Ch02 — Dielectric | `\omega` | `kind SoilMoisture.Algorithm.Dielectric.Kinds.angFreqKind` |
| Ch02 — Dielectric | `\sigma` | `kind SoilMoisture.Algorithm.Dielectric.Kinds.conductivityKind` |
| Ch02 — Dielectric | `\varepsilon`, `\varepsilon'`, `\varepsilon''` | `kind SoilMoisture.Algorithm.Dielectric.Kinds.relPermKind` |
| Ch02 — Dielectric | `\varepsilon_0` | `kind SoilMoisture.Algorithm.Dielectric.Kinds.vacPermKind` |
| Ch02 — Dielectric | `\textsf{examPrinciple}` | `api PropertyKindCalculus.KindOfProperty.examPrinciple` |
| Ch02 — Dielectric proof | `k_1`, `k_2` | `kind SoilMoisture.Algorithm.Dielectric.Kinds.clayPctKind`, `kind SoilMoisture.Algorithm.Dielectric.Kinds.nIndexKind`, respectively. |
| Ch03 — Forward models | `\lambda` | `api SoilMoisture.Algorithm.AvsWeightedKinds.lmStepAvsWQ` |
| Ch03 — Forward models | Unqualified `\mathtt{a}` | No chapter-root binding; LAVS/GAVS sections use local meanings and the comparison uses explicit `a_L`/`a_G`. |
| Ch03 — Forward models | `\mathtt{a}_{L}`, `\mathtt{a}_{G}` | LAVS uses `kind SoilMoisture.Algorithm.AvsKinds.paramA`; GAVS uses `kind SoilMoisture.Algorithm.AvsKinds.backscatter`. The comparison prose names the field rather than linking its ambiguous unqualified spelling. |
| Ch03 — Forward models | `\sigma` | `kind SoilMoisture.Algorithm.AvsKinds.backscatter`; model-specific display bindings retain their `oneOf` alternatives. |
| Ch04 — Fitting | `K` | `api SoilMoisture.Algorithm.Modules.PipelineParams.fitDates` |
| Ch04 — Fitting | `i` | Removed from diagonal notation; the text names the Gram diagonal directly. |
| Ch04 — Fitting | `k` | `eq smm-glance-fit` (the fit-date index row). |
| Ch04 — Fitting | `e_\mathtt{a}` | `api SoilMoisture.Algorithm.AvsWeightedKinds.normalEqsAvsWQ`. |
| Ch04 — Fitting | `\mathrm{gramAA}` | `kind SoilMoisture.Algorithm.AvsKinds.gramAA`. |
| Ch01a — Glance | `\mathrm{NaN}` | `api Float.nan`. |
| Ch05 — Inversion | `\mathrm{inv}_{\mathrm{dry}}`, `\mathrm{inv}_{\mathrm{wet}}` | `api SoilMoisture.Algorithm.RetrieveAnalytic.invEpsReBranchQ`. |
| Ch05 — Inversion | `\mathrm{relu}` | `api SoilMoisture.Algorithm.Dielectric.Model.qRelu`. |
| Ch05 — Inversion | `k`, `n` | `kind SoilMoisture.Algorithm.Dielectric.Kinds.kLossKind`, `kind SoilMoisture.Algorithm.Dielectric.Kinds.nIndexKind` |
| Ch05 — Inversion | `\theta` (2) | `kind SoilMoisture.Algorithm.Dielectric.Kinds.incAngleDegKind` |
| Ch05 — Inversion | `i` | `api Complex.I` |
| Ch05 — Inversion | `\varepsilon'` | `kind SoilMoisture.Algorithm.Dielectric.Kinds.relPermKind` |
| Ch05 — Inversion | `\Delta` | Raw mathematical notation; the code has no named discriminant declaration. Its three exact spans are exempted below for document-owner review. |
| HCP | `e` | `api Float.exp` |
| HCP | `r` | `kind SoilMoisture.Algorithm.Kinds.reflectivity` |
| HCP | `\sigma`, `\sigma^0` | `kind SoilMoisture.Algorithm.AvsKinds.backscatter` |
| HCP L5 — The Equation | `e` | `api Float.exp` |
| HCP L5 — The Equation | `r` | `kind SoilMoisture.Algorithm.Kinds.reflectivity` |
| HCP L5 — The Equation | `\sigma`, `\sigma^0` | `kind SoilMoisture.Algorithm.AvsKinds.backscatter` |

The binding decisions above account for the document's section-prose references. Symbols without
a matching application declaration are raw only in the exact math spans below; the Stage 1n `i`/`j`
and Ch04 `i` were removed by rewriting prose rather than adding stand-in bindings.

## Short scoped-binding review

The short-binding pass checked the declaration against the sentence or equation context.
The review corrected the real-carrier target in App C, separated Ch02's clay and n-index
kinds, made Ch03's two amplitude meanings explicit, removed the deployment table's ambiguous
source-grid headers in Ch01c, and corrected App D's ridge-weight target. App D's unit-vector
terms remain raw because the fit code has no declaration for that vector; the exact formulas
are listed below. The other short bindings remain the declaration, plane, or equation-row
targets recorded in the table above; notation-only spans remain exact exemptions.
The tokenizer's \mathrm exception set is exactly `m`, `cm`, `km`, `s`, `Hz`, `MHz`, `GHz`,
`dB`, `K`, `rad`, and `deg`; other standalone roman words such as `NaN` and `gramAA`
remain checked symbols.

## Exact plain-math audit exemptions

These exact chapter-and-TeX pairs remain raw math. Each has no corresponding
model declaration; line numbers identify the source span(s).

| Chapter | TeX | File:line | Reason |
|---|---|---|---|
| Remote Sensing of the Surface from Orbit | `m_g` | `Chapters/Ch01_RemoteSensing.lean:102,106` | Gravimetric water-content literature notation; the model declares volumetric moisture, not this notation. |
| The Dielectric of Moist Soil | `m_v` | `Chapters/Ch02_Dielectric.lean:59` | Literature notation for soil moisture, not a model declaration. |
| Appendix A — Metrological Inventory and Index | `\nu` | `Chapters/AppA_KindIndex.lean:182` | Typography example contrasting refractive-index and angular-frequency notation. |
| Appendix A — Metrological Inventory and Index | `\mathrm{m}_{vt}` | `Chapters/AppA_KindIndex.lean:182` | Literature notation shown as a typography example; no declaration uses this glyph. |
| Appendix D — What the Numbers Can Be Trusted To | `v` | `Chapters/AppD_Trust.lean:151` | Arbitrary vector in an eigenvalue argument; no code declaration names it. |
| Appendix D — What the Numbers Can Be Trusted To | `v_\mathtt{a}` | `Chapters/AppD_Trust.lean:151` | Component of the arbitrary vector above; it is mathematical notation, not a code value. |
| Appendix D — What the Numbers Can Be Trusted To | `w_\mathtt{a}^2 v_\mathtt{a}^2` | `Chapters/AppD_Trust.lean:152` | Part of the arbitrary-vector curvature argument; no declaration names the vector component. |
| Appendix D — What the Numbers Can Be Trusted To | `G = J^\top W J + w_\mathtt{a}^2\,e_\mathtt{a}e_\mathtt{a}^\top` | `Chapters/AppD_Trust.lean:129` | The formula uses the unit vector selecting the ridge parameter; no code declaration names that basis vector. The ridge weight is separately linked to `penTRQ` in the surrounding prose. |
| Appendix D — What the Numbers Can Be Trusted To | `G - J^\top W J = w_\mathtt{a}^2\,e_\mathtt{a}e_\mathtt{a}^\top` | `Chapters/AppD_Trust.lean:149` | Same undeclared unit-vector notation in the positive-semidefinite argument. |
| Appendix D — What the Numbers Can Be Trusted To | `f(v) = C\sqrt{v}` | `Chapters/AppD_Trust.lean:263` | Hypothetical carrier function used to illustrate contraction; not a model declaration. |
| Appendix D — What the Numbers Can Be Trusted To | `C` | `Chapters/AppD_Trust.lean:263,265` | Constant in the hypothetical contraction example; not a model declaration. |
| Appendix D — What the Numbers Can Be Trusted To | `C^2` | `Chapters/AppD_Trust.lean:264` | Fixed point in the hypothetical contraction example; not a model declaration. |
| Appendix D — What the Numbers Can Be Trusted To | `f'(C^2) = 1/2` | `Chapters/AppD_Trust.lean:264` | Derivative in the hypothetical contraction example; not a model declaration. |
| Appendix D — What the Numbers Can Be Trusted To | `u(\sqrt{x}) = u(x)` | `Chapters/AppD_Trust.lean:264` | Hypothetical carrier rule illustrating repeated uncertainty amplification. |
| Appendix D — What the Numbers Can Be Trusted To | `u(\sqrt{x}) = u(x)/2\sqrt{x}` | `Chapters/AppD_Trust.lean:289` | General uncertainty-propagation formula, not a model declaration. |
| Inversion: Recovering Soil Moisture | `-2q_0/(q_1+\sqrt{\Delta})` | `Chapters/Ch05_Inversion.lean:229` | Derived discriminant notation; the implementation expands the expression and declares no `\Delta` symbol. |
| Inversion: Recovering Soil Moisture | `-q_1+\sqrt{\Delta}` | `Chapters/Ch05_Inversion.lean:230` | Derived discriminant notation; the implementation expands the expression and declares no `\Delta` symbol. |
| Inversion: Recovering Soil Moisture | `(\sqrt{\Delta}-q_1)/(2q_2)` | `Chapters/Ch05_Inversion.lean:245` | Textbook discriminant notation; the implementation expands the expression and declares no `\Delta` symbol. |

## Using it

Add the package as a dependency, pinning `rev` to a PKC commit that contains this directory:

```toml
[[require]]
name = "LinkedEquations"
git = "https://github.com/nasa-jpl/PropertyKindCalculus"
rev = "<PKC commit SHA>"
subDir = "linked-equations"
```

A document defines a resolver for its own declaration and domain targets, then registers the
equation directive, symbols directive, and inline math role:

```lean
import LinkedEquations
import VersoManual

open Verso Doc Elab
open Verso.Genre.Manual
open LinkedEquations

private def documentResolver : Resolver :=
  { resolve := fun kind args => do
      match kind, args with
      | "api", [decl] =>
          pure <| some <| .url s!"api/{decl}" decl
      | "kind", [decl] =>
          pure <| some <| .domain `DocumentKinds decl decl
      | _, _ => pure none }

@[directive]
def equation : DirectiveExpanderOf Unit :=
  equationDirective documentResolver

@[directive]
def symbols : DirectiveExpanderOf Unit :=
  symbolsDirective documentResolver

@[role]
def m : RoleExpanderOf Unit :=
  inlineMathRole
```
