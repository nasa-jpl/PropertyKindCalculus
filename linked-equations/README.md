# Linked equations

`LinkedEquations.lean` is a standalone Verso extension for build-checked equation and inline-math
symbols. A document supplies its own resolver; this package does not depend on the application
whose document it checks.

## Binding rules

`:::equation` and `{m}` math use the same symbol matcher and binding syntax. Resolver-backed
targets include `plane`, `api`, `kind`, and `ref`; local targets include `bound`, `index`, and
`def`. `oneOf` checks every resolver-provided alternative and renders each link in a display
where-list, but inline math rejects it with the diagnostic
`inline: '<key>' has several targets here; bind the one this sentence means`. Its resolver-backed
alternatives may use `plane`, `api`, or `kind`; the resolver decides which targets are valid.

Literal Greek letters in U+0370–U+03FF and U+1F00–U+1FFF are symbols and must be bound by their
literal character.

The wrappers `\mathbf`, `\boldsymbol`, `\mathit`, `\mathsf`, `\mathcal`, `\mathbb`, and `\mathrm`
preserve Greek letters as styled symbols, whether the argument is a literal letter or a Greek
command; the wrapper remains part of the binding key. One `normalizeTeX` pass canonicalizes nested
accent and style spellings and removes insignificant whitespace between commands and arguments and
inside groups. Its source map keeps rendered link ranges on the original TeX.

The accent is part of a symbol key for `\hat`, `\bar`, `\tilde`, `\dot`, `\ddot`, `\vec`,
`\check`, `\breve`, `\overline`, `\widehat`, and `\widetilde`. Braced and unbraced one-token
arguments name the same accented symbol. An unbraced accent consumes exactly one letter, literal
Greek character, or control word; a following group is separate. An accented symbol never matches
its unaccented letter. An accented argument with no letter, such as `\overline{3}`, is not a
symbol.

The whole contents of `\operatorname{…}`, `\operatorname*{…}`, and `\mathop{\mathrm{…}}` form one
optional operator symbol. Bind it to a declaration to link it; with no binding it is accepted
unlinked, and its letters are never separate symbols. If a bound optional operator is followed by
`\limits` or `\nolimits`, its link is wrapped in `\mathop` so the modifier stays on the operator;
an unbound operator is left unchanged.

`\text`, `\mbox`, `\textnormal`, `\textmd`, `\textup`, `\emph`, `\textrm`, `\textsf`, `\texttt`,
`\textbf`, and `\textit` are prose commands. Their literal contents are never symbols; only
`$…$` and `\(...\)` embedded in a text group are tokenized as math. Unknown `\text…` commands
followed by a group fail with the command named. A binding cannot use a whole text group as its
key: migrate symbol bindings to the corresponding `\math…` style, such as `\textsf{R}` to
`\mathsf{R}` or `\textbf{x}` to `\mathbf{x}`. Text groups inside a larger key retain their
whitespace collapsed to one space, so `x_{\textit{in situ}}` and `x_{\textit{insitu}}` remain
distinct keys.

Use `bound` only for variables bound by a supported sum, product, min, max, argmin, argmax,
`\bigcup`, `\bigcap`, `\bigvee`, `\bigwedge`, set builder, `\forall`, or `\exists`; in an operator
limit, only variables before its first relation are bound, so limits and superscripts remain free. If that
prefix has no symbol, the variables between the first and second relations are bound instead:
`\sum_{i \le n}` binds `i`, and `\min_{0 \le i \le 3}` binds `i` while keeping both limits free.
For `\forall` and `\exists`, segment `S` ends at the first top-level comma, colon, `\colon`, `\mid`,
non-decimal period, closing `)`, `]`, or `}` for a group opened before the quantifier, or the end
of the formula; spacing commands never end it. A period is decimal only between digits at the
baseline, outside subscript and superscript arguments. Split `S` at top-level relations. With at
least two relations, bind the middle part if it is exactly one symbol token; otherwise, if the
prefix before the first relation is exactly one symbol token, bind it. If neither rule matches,
bind only the leading symbol token, including its accents, styles, indices, and primes. Token
extents come from the same normalized tokenizer and key matcher used for binding keys.
Relation scans skip control sequences and spacing commands such as `\:` and `\,`; only bare
relation characters and relation control words delimit operator binders.
Binder
relations include `=`, `<`, `>`, `\le`, `\leq`, `\leqslant`, `\ge`, `\geq`, `\geqslant`, `\in`,
`\notin`, `\ni`, `\subset`, `\subseteq`, `\supset`, `\supseteq`, `\ne`, and `\neq`. Use `index`
only when every occurrence is inside `[...]` or a subscript. `def` may bind the head of an indexed
left side (`x[t]` or `x_{t}`) or each symbol in a tuple left side; its indices still need their
own valid binding. A `def` head must start its definition row, after row-start whitespace, an
alignment `&`, a TeX spacing command (`\quad`, `\qquad`, `\,`, `\;`, `\:`, `\!`, `\ `, or `~`) or a
dimension command (`\hspace{…}`, `\hspace*{…}`, `\kern…`, `\mkern…`, or `\hskip…`), a `\\` row
break, or a comma inside a tuple; an embedded occurrence such as `2x=1`
is not a definition. A symbol must link to a checked target, not an unchecked prose stand-in.

An equation makes its bindings visible after the block in the current section. Subsections inherit
parent bindings, siblings do not, and later bindings shadow earlier ones. `:::symbols` introduces
resolver-backed bindings without visible output and accepts `eq <tag>` to link a key to the equation
in the tagged section that binds it. `ref` is rejected in `:::symbols` because a prose label is not
a checked declaration; local `bound`, `index`, and `def` bindings must come from an equation so
inline references can link to its where-list.

Standalone `\mathrm{word}` groups are symbol tokens except for the unit labels `m`, `cm`, `km`,
`s`, `Hz`, `MHz`, `GHz`, `dB`, `K`, `rad`, and `deg`. Compound unit expressions built only from
those labels, digits, whitespace, `/`, `^`, exponent-sign `-`, `.`, `\cdot`, `\,`, `\;`, `\:`,
`\!`, and braces are also notation, including `\mathrm{m/s}`, `\mathrm{m^{-1}}`,
`\mathrm{m\,s^{-1}}`, `\mathrm{m s^{-1}}`, and `\mathrm{dB/K}`. A minus outside an exponent does
not make subtraction a unit: `\mathrm{m-s}` remains a symbol. Other content, such as
`\mathrm{m/foo}` or `\mathrm{ms x}`, remains a symbol. A group inside a matched composite key such
as `\rho_{\mathrm{target}}` remains covered by that binding.

The document's generator can call `auditPlainMath part exemptions` to reject symbol-bearing plain
`$` math. Each `PlainMathExemption` records a chapter and the exact TeX and is only for notation
with no declaration.

## Using it

Without JavaScript (for example, in a PDF that WeasyPrint renders from the HTML), the TeX source
remains visible and each bound symbol links to its resolved target. A target given as an explicit
URL keeps that URL. Every other href is relative to the page that contains the equation, so a PDF
renderer must resolve it against that page's published location, which is not necessarily the
site root. For example, the `--site-url` option of the separate
[html-to-pdf.lean](https://github.com/Open-MBEE/html-to-pdf.lean) tool takes the published URL of
the rendered page's directory. PKC's own blueprint does not use this package, and its
`blueprint/scripts/render-pdf.sh` calls WeasyPrint directly without a site URL.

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
