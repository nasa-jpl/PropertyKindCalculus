import Lean
import Lean.Data.Json.FromToJson
import Verso
import Verso.Doc.Elab.Monad
import VersoManual
import VersoBlueprint.Math
import VersoBlueprint.MathLint

open Lean Elab
open Verso Doc Elab
open Verso.Genre.Manual
open Verso.ArgParse
open Lean.Doc (CodeBlockView InlineView ParaView VersoBlock VersoInline)

/-!
# Linked equation bindings

Resolver-provided `plane`, `api`, `ref`, and `kind` targets are checked during elaboration. In
`:::symbols`, `eq <tag>` links a key to the equation in that tagged section that binds it, while
section `ref` targets are rejected because their prose labels are not checked declarations. Use
`bound` only for variables bound by a supported sum/product/min/max/argmin subscript, set builder,
or `\forall`; use `index` only when every occurrence is inside `[...]` or a `_` subscript; use
`def` only when a line defines the symbol with `=`. `oneOf` checks every resolver-provided
alternative and renders every link in display equation where-lists. Inline math rejects a
`oneOf` binding; bind the target that sentence means.

`{m}``…`` uses those same symbol bindings for inline TeX. Equations and `:::symbols` blocks register
bindings in their current section; subsections inherit parent bindings, sibling sections do not,
and later bindings in one section shadow earlier ones. `:::symbols` accepts only resolver-backed
bindings (`plane`, `api`, `kind`, `eq`, and `oneOf`); local `bound`, `index`, and `def` bindings
must be introduced by an equation so inline references can link to its where-list.
Standalone `\mathrm{word}` groups are symbol tokens except for `m`, `cm`, `km`, `s`, `Hz`, `MHz`,
`GHz`, `dB`, `K`, `rad`, and `deg`.
-/

namespace LinkedEquations

inductive Target where
  | domain (domain : Name) (key : String) (label : String)
  | url (href : String) (label : String)
  | equation (sectionTag : String) (key : String) (label : String)
deriving Inhabited, ToJson, FromJson, Repr, BEq

structure Resolver where
  resolve : (kind : String) → (args : List String) → DocElabM (Option Target)

inductive BindingTarget where
  | target (target : Target)
  | bound (description : String)
  | index (description : String)
  | definition (description : String)
  | oneOf (targets : List Target)
deriving Inhabited, ToJson, FromJson, BEq

structure EquationBinding where
  key : String
  target : BindingTarget
deriving Inhabited, ToJson, FromJson, BEq

structure EquationMatch where
  lineIndex : Nat
  start : Nat
  stop : Nat
  bindingIndex : Nat
deriving Inhabited, ToJson, FromJson, BEq

private structure EquationMatchSourceRange where
  matchInfo : EquationMatch
  sourceStart : Nat
  sourceStop : Nat

structure EquationData where
  equationKey : String
  sectionTag? : Option String := none
  lines : List String
  bindings : List EquationBinding
  ranges : List EquationMatch
deriving Inhabited, ToJson, FromJson

structure EquationSectionBindingData where
  equationKey : String
  bindingIndex : Nat
  target : BindingTarget
deriving Inhabited, ToJson, FromJson

structure EquationBindingOrigin where
  equationKey : String
  bindingIndex : Nat
deriving Inhabited, ToJson, FromJson

structure ScopeBinding where
  key : String
  target : BindingTarget
  origin? : Option EquationBindingOrigin := none
deriving Inhabited, ToJson, FromJson

structure ScopeRegistration where
  frameKey : String
  bindings : List ScopeBinding
deriving Inhabited, ToJson, FromJson

structure InlineMathData where
  source : String
  bindings : List ScopeBinding
  ranges : List EquationMatch
deriving Inhabited, ToJson, FromJson

initialize scopeRegistry : SimplePersistentEnvExtension ScopeRegistration (Array ScopeRegistration) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state entry => state.push entry
    addImportedFn := fun imports => imports.foldl (· ++ ·) #[]
  }

private structure SymbolToken where
  value : String
  start : Nat
  stop : Nat
  optional : Bool := false
  styleDepth : Nat := 0
deriving Inhabited

private structure KeyPattern where
  tokens : Array String
  gaps : Array String
  suffix : String
deriving Inhabited

instance : Quote Target where
  quote
    | .domain domain key label =>
      Syntax.mkCApp ``Target.domain #[quote domain, quote key, quote label]
    | .url href label => Syntax.mkCApp ``Target.url #[quote href, quote label]
    | .equation sectionTag key label =>
      Syntax.mkCApp ``Target.equation #[quote sectionTag, quote key, quote label]

instance : Quote BindingTarget where
  quote
    | .target target => Syntax.mkCApp ``BindingTarget.target #[quote target]
    | .bound description => Syntax.mkCApp ``BindingTarget.bound #[quote description]
    | .index description => Syntax.mkCApp ``BindingTarget.index #[quote description]
    | .definition description => Syntax.mkCApp ``BindingTarget.definition #[quote description]
    | .oneOf targets => Syntax.mkCApp ``BindingTarget.oneOf #[quote targets]

instance : Quote EquationBinding where
  quote binding :=
    Syntax.mkCApp ``EquationBinding.mk #[quote binding.key, quote binding.target]

instance : Quote EquationMatch where
  quote matchInfo := Syntax.mkCApp ``EquationMatch.mk
    #[quote matchInfo.lineIndex, quote matchInfo.start, quote matchInfo.stop,
      quote matchInfo.bindingIndex]

instance : Quote EquationData where
  quote equation := Syntax.mkCApp ``EquationData.mk
    #[quote equation.equationKey, quote equation.sectionTag?, quote equation.lines,
      quote equation.bindings,
      quote equation.ranges]

instance : Quote EquationBindingOrigin where
  quote origin := Syntax.mkCApp ``EquationBindingOrigin.mk
    #[quote origin.equationKey, quote origin.bindingIndex]

instance : Quote ScopeBinding where
  quote binding := Syntax.mkCApp ``ScopeBinding.mk
    #[quote binding.key, quote binding.target, quote binding.origin?]

instance : Quote InlineMathData where
  quote data := Syntax.mkCApp ``InlineMathData.mk
    #[quote data.source, quote data.bindings, quote data.ranges]

private def greekCommands : List String :=
  ["alpha", "beta", "gamma", "delta", "epsilon", "varepsilon", "zeta", "eta",
   "theta", "vartheta", "iota", "kappa", "lambda", "mu", "nu", "xi", "pi",
   "varpi", "rho", "varrho", "sigma", "varsigma", "tau", "upsilon", "phi",
   "varphi", "chi", "psi", "omega", "Gamma", "Delta", "Theta", "Lambda",
   "Xi", "Pi", "Sigma", "Upsilon", "Phi", "Psi", "Omega"].map
    (fun command => "\\" ++ command)

private def letterlikeCommands : List String :=
  ["\\ell", "\\hbar", "\\imath", "\\jmath", "\\wp", "\\Re", "\\Im", "\\aleph",
   "\\beth", "\\eth"]

private def symbolLetterCommands : List String :=
  greekCommands ++ letterlikeCommands

private def isAsciiLetter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def isGreekLetter (c : Char) : Bool :=
  (0x0370 ≤ c.val && c.val ≤ 0x03FF) || (0x1F00 ≤ c.val && c.val ≤ 0x1FFF)

private def accentCommands : List String :=
  ["hat", "bar", "tilde", "dot", "ddot", "vec", "check", "breve", "overline",
   "widehat", "widetilde"]

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def mathrmUnitWords : List String :=
  ["m", "cm", "km", "s", "Hz", "MHz", "GHz", "dB", "K", "rad", "deg"]

private def mathStyleCommands : List String :=
  ["mathrm", "mathbf", "mathit", "mathsf", "mathtt", "mathcal", "mathscr",
   "mathfrak", "mathbb", "boldsymbol", "bm"]

private def mathAtomCommands : List String :=
  ["mathop", "mathbin", "mathrel", "mathord", "mathopen", "mathclose", "mathpunct"]

private def mathStyleSwitchCommands : List String :=
  ["displaystyle", "textstyle", "scriptstyle", "scriptscriptstyle"]

private def styledSymbolCommands : List String :=
  mathStyleCommands

private def canonicalStyledSymbolCommand (command : String) : String :=
  command

private def textGroupCommands : List String :=
  ["text", "mbox", "textnormal", "textmd", "textup", "emph", "textrm",
   "textsf", "texttt", "textbf", "textit"]

private def texCommandArgumentArity (command : String) : Nat :=
  if ["frac", "dfrac", "tfrac"].contains command then 2
  else if command == "operatorname" || command == "operatorname*" then 1
  else if accentCommands.contains command || styledSymbolCommands.contains command ||
      textGroupCommands.contains command then 1
  else 0

private def charsToString (chars : Array Char) (start stop : Nat) : String :=
  String.ofList (chars.extract start stop).toList

private def isMathrmUnitContent (content : String) : Bool := Id.run do
  let chars := content.toList.toArray
  let mut index := 0
  let mut unitCount := 0
  let mut braceDepth := 0
  let mut exponentBraceDepth := 0
  let mut pendingExponent := false
  while index < chars.size do
    if isAsciiLetter chars[index]! then
      let start := index
      while index < chars.size && isAsciiLetter chars[index]! do
        index := index + 1
      let word := charsToString chars start index
      if !mathrmUnitWords.contains word then return false
      unitCount := unitCount + 1
      pendingExponent := false
    else if index + 2 <= chars.size &&
        (charsToString chars index (index + 2) == "\\," ||
          charsToString chars index (index + 2) == "\\;" ||
          charsToString chars index (index + 2) == "\\:" ||
          charsToString chars index (index + 2) == "\\!") then
      index := index + 2
    else if index + 5 <= chars.size &&
        charsToString chars index (index + 5) == "\\cdot" then
      index := index + 5
    else if chars[index]! == '{' then
      braceDepth := braceDepth + 1
      if pendingExponent then exponentBraceDepth := braceDepth
      pendingExponent := false
      index := index + 1
    else if chars[index]! == '}' then
      if braceDepth == 0 then return false
      if exponentBraceDepth == braceDepth then exponentBraceDepth := 0
      braceDepth := braceDepth - 1
      index := index + 1
    else if chars[index]! == '^' then
      pendingExponent := true
      index := index + 1
    else if chars[index]! == '-' then
      if !pendingExponent && exponentBraceDepth == 0 then return false
      pendingExponent := false
      index := index + 1
    else if isAsciiDigit chars[index]! || chars[index]! == '/' || chars[index]! == '.' ||
        chars[index]! == ' ' ||
        chars[index]! == '\t' || chars[index]! == '\n' || chars[index]! == '\r' then
      pendingExponent := false
      index := index + 1
    else
      return false
  return unitCount > 0 && braceDepth == 0

private def matchingBraceEnd (chars : Array Char) (braceStart : Nat) : Option Nat := Id.run do
  if chars[braceStart]? != some '{' then return none
  let mut depth := 0
  let mut i := braceStart
  while i < chars.size do
    if chars[i]! == '\\' then
      i := i + 2
    else
      if chars[i]! == '{' then
        depth := depth + 1
      else if chars[i]! == '}' then
        depth := depth - 1
        if depth == 0 then return some (i + 1)
      i := i + 1
  return none

private def isTeXWhitespace (char : Char) : Bool :=
  char == ' ' || char == '\t' || char == '\n' || char == '\r'

private def skipTeXWhitespace (chars : Array Char) (start stop : Nat) : Nat := Id.run do
  let mut cursor := start
  while cursor < stop && isTeXWhitespace chars[cursor]! do
    cursor := cursor + 1
  return cursor

private def dimensionCommands :=
  ["hspace", "kern", "mkern", "hskip"]

private def dimensionSpacingCommands := dimensionCommands.map ("\\" ++ ·)

private def spacingCommands :=
  ["\\quad", "\\qquad", "\\,", "\\;", "\\:", "\\!", "\\ ", "~"] ++ dimensionSpacingCommands

private def dimensionArgumentCoreEnd (chars : Array Char) (start stop : Nat) : Nat := Id.run do
  let argumentStart := skipTeXWhitespace chars start stop
  if argumentStart >= stop then return argumentStart
  if chars[argumentStart]! == '{' then
    match matchingBraceEnd chars argumentStart with
    | some groupEnd => return if groupEnd ≤ stop then groupEnd else argumentStart + 1
    | none => return argumentStart + 1
  if chars[argumentStart]! == '\\' then
    let mut commandEnd := argumentStart + 1
    while commandEnd < stop && isAsciiLetter chars[commandEnd]! do
      commandEnd := commandEnd + 1
    if commandEnd > argumentStart + 1 then return commandEnd
    return argumentStart + 1
  let mut cursor := argumentStart
  if chars[cursor]! == '+' || chars[cursor]! == '-' then
    cursor := cursor + 1
  let mut sawDigit := false
  while cursor < stop && (isAsciiDigit chars[cursor]! || chars[cursor]! == '.') do
    if isAsciiDigit chars[cursor]! then sawDigit := true
    cursor := cursor + 1
  if sawDigit then
    while cursor < stop && isAsciiLetter chars[cursor]! do
      cursor := cursor + 1
    return cursor
  return argumentStart + 1

private def skipDimensionArgument (chars : Array Char) (start stop : Nat) : Nat := Id.run do
  let argumentStart := skipTeXWhitespace chars start stop
  let coreStop := dimensionArgumentCoreEnd chars start stop
  if argumentStart < stop && chars[argumentStart]! != '{' then
    return skipTeXWhitespace chars coreStop stop
  return coreStop

private def skipSpacingCommand? (chars : Array Char) (start stop : Nat) : Option Nat :=
  Id.run do
    for command in spacingCommands do
      let commandEnd := start + command.toList.length
      let needsWordBoundary := command.toList.any isAsciiLetter
      if commandEnd ≤ stop && charsToString chars start commandEnd == command &&
          (!needsWordBoundary || !((chars[commandEnd]?).any isAsciiLetter)) then
        let argumentStart :=
          if command == "\\hspace" && chars[commandEnd]? == some '*' then commandEnd + 1
          else commandEnd
        if dimensionSpacingCommands.contains command then
          return some (max commandEnd (skipDimensionArgument chars argumentStart stop))
        return some commandEnd
    return none

private def accentArgumentEnd (chars : Array Char) (start stop : Nat) : Nat := Id.run do
  let argumentStart := skipTeXWhitespace chars start stop
  if argumentStart >= stop then return argumentStart
  if chars[argumentStart]! == '{' then
    return (matchingBraceEnd chars argumentStart).getD (argumentStart + 1)
  if chars[argumentStart]! != '\\' then return argumentStart + 1
  let mut cursor := argumentStart + 1
  while cursor < stop && isAsciiLetter chars[cursor]! do
    cursor := cursor + 1
  if cursor == argumentStart + 1 then return cursor
  return cursor

private structure MappedTeXChar where
  value : Char
  sourceStart : Nat
  sourceStop : Nat
deriving Inhabited

private structure NormalizedTeX where
  text : String
  chars : Array Char
  sourceStarts : Array Nat
  sourceStops : Array Nat
  sourceLength : Nat
  tokens : Array SymbolToken
  error? : Option String
  wholeTextGroup : Bool
deriving Inhabited

private def appendSourceChars (source : Array Char) (output : Array MappedTeXChar)
    (start stop : Nat) : Array MappedTeXChar := Id.run do
  let mut output := output
  for index in [start:stop] do
    output := output.push
      { value := source[index]!, sourceStart := index, sourceStop := index + 1 }
  return output

private def appendMappedText (output : Array MappedTeXChar) (text : String)
    (sourceStart sourceStop : Nat) : Array MappedTeXChar := Id.run do
  let mut output := output
  for value in text.toList do
    output := output.push { value, sourceStart, sourceStop }
  return output

private inductive TeXMode where
  | math
  | text
deriving Inhabited, BEq

private inductive TeXStop where
  | rangeEnd
  | brace
  | dollar
  | mathParen
deriving Inhabited, BEq

private structure TeXDescent where
  mapped : Array MappedTeXChar := #[]
  tokens : Array SymbolToken := #[]
  hadEmbeddedMath : Bool := false
  containsIdentifier : Bool := false
  hasOperator : Bool := false
  error? : Option String := none
  wholeTextGroup : Bool := false
  next : Nat := 0
deriving Inhabited

private def styledTeXKey (styles : List String) (value : String) : String :=
  styles.reverse.foldl (fun inner style => "\\" ++ style ++ "{" ++ inner ++ "}") value

private def mappedTeXText (mapped : Array MappedTeXChar) (start stop : Nat) : String :=
  String.ofList ((mapped.extract start stop).map (·.value)).toList

private def shiftSymbolTokens (tokens : Array SymbolToken) (offset : Nat) :
    Array SymbolToken :=
  tokens.map fun token =>
    { token with start := token.start + offset, stop := token.stop + offset }

private def firstTeXError (current next : Option String) : Option String :=
  match current with
  | some error => some error
  | none => next

private def isMathOperatorChar (char : Char) : Bool :=
  char == '+' || char == '-' || char == '=' || char == '<' || char == '>' ||
    char == '/' || char == '*' || char == '|' || char == ',' || char == ':' ||
    char == ';' || char == '×' || char == '÷' || char == '±' || char == '∓'

private def mathOperatorCommands : List String :=
  ["times", "cdot", "div", "pm", "mp", "le", "leq", "ge", "geq", "lt", "gt",
   "in", "notin", "subset", "subseteq", "cup", "cap", "to", "rightarrow",
   "mapsto", "perp", "parallel", "approx", "sim", "equiv", "neq", "ne",
   "land", "lor", "sum", "prod", "int", "min", "max", "argmin", "argmax"]

private def mappedEndsWithControlWord (mapped : Array MappedTeXChar) : Bool := Id.run do
  let mut start := mapped.size
  while start > 0 && isAsciiLetter mapped[start - 1]!.value do
    start := start - 1
  let mut slashStart := start
  while slashStart > 0 && mapped[slashStart - 1]!.value == '\\' do
    slashStart := slashStart - 1
  return (start - slashStart) % 2 == 1

private partial def descendTeXRange (source : Array Char) (start stop : Nat)
    (mode : TeXMode) (styles : List String) (stopAt : TeXStop) : TeXDescent := Id.run do
  let mut output := #[]
  let mut tokens := #[]
  let mut hadEmbeddedMath := false
  let mut containsIdentifier := false
  let mut hasOperator := false
  let mut error? := none
  let mut wholeTextGroup := false
  let mut index := start
  let mut fuel := stop - start + 1
  while index < stop && fuel > 0 do
    fuel := fuel - 1
    let previousIndex := index
    let previousOutputSize := output.size
    let previousWholeTextGroup := wholeTextGroup
    let atStop :=
      match stopAt with
      | .rangeEnd => false
      | .brace => source[index]? == some '}'
      | .dollar => source[index]? == some '$'
      | .mathParen => source[index]? == some '\\' && source[index + 1]? == some ')'
    if atStop then
      return {
        mapped := output
        tokens
        hadEmbeddedMath
        containsIdentifier
        hasOperator
        error?
        wholeTextGroup
        next := index
      }
    else if mode == .text && source[index]! == '$' then
      let openerStart := output.size
      output := appendSourceChars source output index (index + 1)
      let child := descendTeXRange source (index + 1) stop .math [] .dollar
      let contentOffset := output.size
      output := output ++ child.mapped
      tokens := tokens ++ shiftSymbolTokens child.tokens contentOffset
      error? := firstTeXError error? child.error?
      containsIdentifier := containsIdentifier || child.containsIdentifier
      hasOperator := hasOperator || child.hasOperator
      hadEmbeddedMath := true
      if child.next < stop && source[child.next]? == some '$' then
        output := appendSourceChars source output child.next (child.next + 1)
        index := child.next + 1
      else
        index := child.next
      if output.size == openerStart then
        panic! "TeX descent failed to consume a dollar opener"
    else if mode == .text && source[index]! == '\\' &&
        source[index + 1]? == some '(' then
      let openerStart := output.size
      output := appendSourceChars source output index (index + 2)
      let child := descendTeXRange source (index + 2) stop .math [] .mathParen
      let contentOffset := output.size
      output := output ++ child.mapped
      tokens := tokens ++ shiftSymbolTokens child.tokens contentOffset
      error? := firstTeXError error? child.error?
      containsIdentifier := containsIdentifier || child.containsIdentifier
      hasOperator := hasOperator || child.hasOperator
      hadEmbeddedMath := true
      if child.next + 1 < stop && source[child.next]? == some '\\' &&
          source[child.next + 1]? == some ')' then
        output := appendSourceChars source output child.next (child.next + 2)
        index := child.next + 2
      else
        index := child.next
      if output.size == openerStart then
        panic! "TeX descent failed to consume a parenthesis math opener"
    else if mode == .text && isTeXWhitespace source[index]! then
      let mut next := index + 1
      while next < stop && isTeXWhitespace source[next]! do
        next := next + 1
      output := output.push { value := ' ', sourceStart := index, sourceStop := next }
      index := next
    else if mode == .math && isTeXWhitespace source[index]! then
      let mut next := index + 1
      while next < stop && isTeXWhitespace source[next]! do
        next := next + 1
      let mut wordStart := index
      while wordStart > start && isAsciiLetter source[wordStart - 1]! do
        wordStart := wordStart - 1
      if wordStart > start && source[wordStart - 1]! == '\\' &&
          next < stop && isAsciiLetter source[next]! then
        output := output.push
          { value := ' ', sourceStart := index, sourceStop := next }
      index := next
    else if source[index]! == '{' then
      let groupStart := index
      output := output.push
        { value := '{', sourceStart := index, sourceStop := index + 1 }
      let contentOffset := output.size
      let child := descendTeXRange source (index + 1) stop mode styles .brace
      output := output ++ child.mapped
      tokens := tokens ++ shiftSymbolTokens child.tokens contentOffset
      error? := firstTeXError error? child.error?
      hadEmbeddedMath := hadEmbeddedMath || child.hadEmbeddedMath
      containsIdentifier := containsIdentifier || child.containsIdentifier
      hasOperator := hasOperator || child.hasOperator
      if child.next < stop && source[child.next]? == some '}' then
        output := output.push
          { value := '}', sourceStart := child.next, sourceStop := child.next + 1 }
        index := child.next + 1
      else
        index := child.next
      if index ≤ groupStart then
        panic! "TeX descent failed to advance past a group"
    else if source[index]! == '\\' then
      let mut commandEnd := index + 1
      while commandEnd < stop && isAsciiLetter source[commandEnd]! do
        commandEnd := commandEnd + 1
      if commandEnd == index + 1 then
        output := appendSourceChars source output index (min stop (index + 2))
        if mode == .math && source[index + 1]? == some ')' then
          hasOperator := true
        index := min stop (index + 2)
      else
        let command := charsToString source (index + 1) commandEnd
        let knownTextCommand := textGroupCommands.contains command
        let unknownTextCommand := command.startsWith "text" && !knownTextCommand &&
          !mathStyleSwitchCommands.contains command
        let textPrefixStop :=
          if unknownTextCommand && source[commandEnd]? == some '*' then commandEnd + 1
          else commandEnd
        let textGroupStart := skipTeXWhitespace source textPrefixStop stop
        if unknownTextCommand && source[textGroupStart]? == some '{' then
          let groupOutputStart := output.size
          error? := firstTeXError error? (some s!"equation: unknown text command '\\{command}'")
          output := appendSourceChars source output index textPrefixStop
          output := output.push
            { value := '{', sourceStart := textGroupStart, sourceStop := textGroupStart + 1 }
          let contentOffset := output.size
          let child := descendTeXRange source (textGroupStart + 1) stop .text [] .brace
          output := output ++ child.mapped
          tokens := tokens ++ shiftSymbolTokens child.tokens contentOffset
          error? := firstTeXError error? child.error?
          hadEmbeddedMath := hadEmbeddedMath || child.hadEmbeddedMath
          containsIdentifier := containsIdentifier || child.containsIdentifier
          hasOperator := hasOperator || child.hasOperator
          if child.next < stop && source[child.next]? == some '}' then
            output := output.push
              { value := '}', sourceStart := child.next, sourceStop := child.next + 1 }
            index := child.next + 1
          else
            index := child.next
          wholeTextGroup := wholeTextGroup ||
            (groupOutputStart == 0 && index == stop)
        else if mode == .math && command == "operatorname" then
          let prefixStop :=
            if source[commandEnd]? == some '*' then commandEnd + 1 else commandEnd
          let groupStart := skipTeXWhitespace source prefixStop stop
          if source[groupStart]? == some '{' then
            let groupOutputStart := output.size
            output := appendSourceChars source output index prefixStop
            output := output.push
              { value := '{', sourceStart := groupStart, sourceStop := groupStart + 1 }
            let child := descendTeXRange source (groupStart + 1) stop .text [] .brace
            output := output ++ child.mapped
            error? := firstTeXError error? child.error?
            containsIdentifier := containsIdentifier || child.containsIdentifier
            if child.next < stop && source[child.next]? == some '}' then
              output := output.push
                { value := '}', sourceStart := child.next, sourceStop := child.next + 1 }
              index := child.next + 1
            else
              index := child.next
            tokens := tokens.push
              { value := mappedTeXText output groupOutputStart output.size
                start := groupOutputStart
                stop := output.size
                optional := true }
          else
            output := appendSourceChars source output index prefixStop
            index := prefixStop
        else if mode == .math && textGroupCommands.contains command then
          let groupStart := skipTeXWhitespace source commandEnd stop
          if source[groupStart]? == some '{' then
            let groupOutputStart := output.size
            output := appendSourceChars source output index commandEnd
            output := output.push
              { value := '{', sourceStart := groupStart, sourceStop := groupStart + 1 }
            let contentOffset := output.size
            let child := descendTeXRange source (groupStart + 1) stop .text [] .brace
            output := output ++ child.mapped
            tokens := tokens ++ shiftSymbolTokens child.tokens contentOffset
            error? := firstTeXError error? child.error?
            hadEmbeddedMath := hadEmbeddedMath || child.hadEmbeddedMath
            containsIdentifier := containsIdentifier || child.containsIdentifier
            hasOperator := hasOperator || child.hasOperator
            if child.next < stop && source[child.next]? == some '}' then
              output := output.push
                { value := '}', sourceStart := child.next, sourceStop := child.next + 1 }
              index := child.next + 1
            else
              index := child.next
            wholeTextGroup := wholeTextGroup || (groupOutputStart == 0)
            if output.size <= groupOutputStart then
              panic! "TeX text group failed to advance"
          else
            output := appendSourceChars source output index commandEnd
            index := commandEnd
        else if mode == .text && knownTextCommand then
          let groupStart := skipTeXWhitespace source commandEnd stop
          if source[groupStart]? == some '{' then
            output := appendSourceChars source output index commandEnd
            output := output.push
              { value := '{', sourceStart := groupStart, sourceStop := groupStart + 1 }
            let contentOffset := output.size
            let child := descendTeXRange source (groupStart + 1) stop .text [] .brace
            output := output ++ child.mapped
            tokens := tokens ++ shiftSymbolTokens child.tokens contentOffset
            error? := firstTeXError error? child.error?
            hadEmbeddedMath := hadEmbeddedMath || child.hadEmbeddedMath
            containsIdentifier := containsIdentifier || child.containsIdentifier
            hasOperator := hasOperator || child.hasOperator
            if child.next < stop && source[child.next]? == some '}' then
              output := output.push
                { value := '}', sourceStart := child.next, sourceStop := child.next + 1 }
              index := child.next + 1
            else
              index := child.next
          else
            output := appendSourceChars source output index commandEnd
            index := commandEnd
        else if mode == .math && mathAtomCommands.contains command then
          let groupStart := skipTeXWhitespace source commandEnd stop
          if source[groupStart]? == some '{' then
            match matchingBraceEnd source groupStart with
            | some groupEnd =>
              if groupEnd ≤ stop then
                let child := descendTeXRange source (groupStart + 1) (groupEnd - 1)
                  .math styles .rangeEnd
                if mappedEndsWithControlWord output &&
                    (child.mapped[0]?.any fun char => isAsciiLetter char.value) then
                  let bodyStart := groupStart + 1
                  output := output.push
                    { value := ' ', sourceStart := bodyStart, sourceStop := bodyStart }
                let contentOffset := output.size
                output := output ++ child.mapped
                tokens := tokens ++ shiftSymbolTokens child.tokens contentOffset
                error? := firstTeXError error? child.error?
                hadEmbeddedMath := hadEmbeddedMath || child.hadEmbeddedMath
                containsIdentifier := containsIdentifier || child.containsIdentifier
                hasOperator := hasOperator || child.hasOperator
                let following := skipTeXWhitespace source groupEnd stop
                if mappedEndsWithControlWord child.mapped &&
                    following < stop && isAsciiLetter source[following]! then
                  output := output.push
                    { value := ' ', sourceStart := groupEnd, sourceStop := following }
                  index := following
                else
                  index := groupEnd
              else
                output := appendSourceChars source output index commandEnd
                index := commandEnd
            | none =>
              output := appendSourceChars source output index commandEnd
              index := commandEnd
          else
            output := appendSourceChars source output index commandEnd
            index := commandEnd
        else if mode == .math && accentCommands.contains command then
          let argumentStart := skipTeXWhitespace source commandEnd stop
          let accentOutputStart := output.size
          output := appendSourceChars source output index commandEnd
          if argumentStart < stop && source[argumentStart]? == some '{' then
            output := output.push
              { value := '{', sourceStart := argumentStart, sourceStop := argumentStart + 1 }
            let child := descendTeXRange source (argumentStart + 1) stop .math styles .brace
            output := output ++ child.mapped
            error? := firstTeXError error? child.error?
            hadEmbeddedMath := hadEmbeddedMath || child.hadEmbeddedMath
            containsIdentifier := containsIdentifier || child.containsIdentifier
            hasOperator := hasOperator || child.hasOperator
            if child.next < stop && source[child.next]? == some '}' then
              output := output.push
                { value := '}', sourceStart := child.next, sourceStop := child.next + 1 }
              index := child.next + 1
            else
              index := child.next
            if child.tokens.any fun token => !token.optional then
              let accentKey := mappedTeXText output accentOutputStart output.size
              tokens := tokens.push
                { value := styledTeXKey styles accentKey
                  start := accentOutputStart
                  stop := output.size
                  styleDepth := styles.length }
          else if argumentStart < stop then
            let argumentStop := Id.run do
              if source[argumentStart]! == '\\' then
                let mut commandEnd := argumentStart + 1
                while commandEnd < stop && isAsciiLetter source[commandEnd]! do
                  commandEnd := commandEnd + 1
                if commandEnd == argumentStart + 1 then
                  return min stop (argumentStart + 2)
                else
                  return commandEnd
              else
                return argumentStart + 1
            output := output.push
              { value := '{', sourceStart := argumentStart, sourceStop := argumentStart }
            let child := descendTeXRange source argumentStart argumentStop .math styles
              .rangeEnd
            output := output ++ child.mapped
            error? := firstTeXError error? child.error?
            hadEmbeddedMath := hadEmbeddedMath || child.hadEmbeddedMath
            containsIdentifier := containsIdentifier || child.containsIdentifier
            hasOperator := hasOperator || child.hasOperator
            output := output.push
              { value := '}', sourceStart := argumentStop, sourceStop := argumentStop }
            index := argumentStop
            if child.tokens.any fun token => !token.optional then
              let accentKey := mappedTeXText output accentOutputStart output.size
              tokens := tokens.push
                { value := styledTeXKey styles accentKey
                  start := accentOutputStart
                  stop := output.size
                  styleDepth := styles.length }
          else
            index := commandEnd
        else if mode == .math && dimensionCommands.contains command then
          let argumentStart :=
            if command == "hspace" && source[commandEnd]? == some '*' then commandEnd + 1
            else commandEnd
          let argumentCoreStart := skipTeXWhitespace source argumentStart stop
          let argumentCoreStop := dimensionArgumentCoreEnd source argumentStart stop
          let argumentStop := skipDimensionArgument source argumentStart stop
          output := appendSourceChars source output index commandEnd
          output := appendSourceChars source output commandEnd argumentStart
          output := appendSourceChars source output argumentCoreStart argumentCoreStop
          if argumentStop > argumentCoreStop && argumentStop < stop &&
              isAsciiLetter source[argumentStop]! then
            output := output.push
              { value := ' ', sourceStart := argumentCoreStop, sourceStop := argumentStop }
          index := max commandEnd argumentStop
        else if mode == .math && ["begin", "end"].contains command &&
            source[commandEnd]? == some '{' then
          let groupEnd := (matchingBraceEnd source commandEnd).getD commandEnd
          let next := max commandEnd groupEnd
          output := appendSourceChars source output index next
          index := next
        else if mode == .math && styledSymbolCommands.contains command then
          let canonicalCommand := canonicalStyledSymbolCommand command
          let groupStart := skipTeXWhitespace source commandEnd stop
          if source[groupStart]? == some '{' then
            let groupOutputStart := output.size
            output := appendMappedText output ("\\" ++ canonicalCommand) index commandEnd
            output := output.push
              { value := '{', sourceStart := groupStart, sourceStop := groupStart + 1 }
            let contentOffset := output.size
            let child := descendTeXRange source (groupStart + 1) stop .math
              (styles ++ [canonicalCommand]) .brace
            output := output ++ child.mapped
            error? := firstTeXError error? child.error?
            hadEmbeddedMath := hadEmbeddedMath || child.hadEmbeddedMath
            containsIdentifier := containsIdentifier || child.containsIdentifier
            hasOperator := hasOperator || child.hasOperator
            if child.next < stop && source[child.next]? == some '}' then
              output := output.push
                { value := '}', sourceStart := child.next, sourceStop := child.next + 1 }
              index := child.next + 1
            else
              index := child.next
            let isMathrmUnit := canonicalCommand == "mathrm" &&
              isMathrmUnitContent (charsToString source (groupStart + 1) child.next)
            let allStyled := child.tokens.all fun token =>
              token.styleDepth > styles.length
            if !isMathrmUnit && !child.tokens.isEmpty && allStyled &&
                !child.hasOperator && !child.hadEmbeddedMath then
              tokens := tokens.push
                { value := mappedTeXText output groupOutputStart output.size
                  start := groupOutputStart
                  stop := output.size
                  styleDepth := styles.length + 1 }
            else if !isMathrmUnit then
              tokens := tokens ++ shiftSymbolTokens child.tokens contentOffset
            else
              hasOperator := hasOperator || child.hasOperator
          else
            output := appendMappedText output ("\\" ++ canonicalCommand) index commandEnd
            index := commandEnd
        else if mode == .math && symbolLetterCommands.contains ("\\" ++ command) then
          let tokenStart := output.size
          output := appendSourceChars source output index commandEnd
          let value := charsToString source index commandEnd
          tokens := tokens.push
            { value := styledTeXKey styles value
              start := tokenStart
              stop := output.size
              styleDepth := styles.length }
          containsIdentifier := true
          index := commandEnd
        else if mode == .text && symbolLetterCommands.contains ("\\" ++ command) then
          output := appendSourceChars source output index commandEnd
          containsIdentifier := true
          index := commandEnd
        else
          let groupStart := skipTeXWhitespace source commandEnd stop
          if mode == .math && mathOperatorCommands.contains command then
            hasOperator := true
          if knownTextCommand then
            if source[groupStart]? == some '{' then
              let groupOutputStart := output.size
              output := appendSourceChars source output index commandEnd
              output := output.push
                { value := '{', sourceStart := groupStart, sourceStop := groupStart + 1 }
              let contentOffset := output.size
              let child := descendTeXRange source (groupStart + 1) stop .text [] .brace
              output := output ++ child.mapped
              tokens := tokens ++ shiftSymbolTokens child.tokens contentOffset
              error? := firstTeXError error? child.error?
              hadEmbeddedMath := hadEmbeddedMath || child.hadEmbeddedMath
              containsIdentifier := containsIdentifier || child.containsIdentifier
              hasOperator := hasOperator || child.hasOperator
              if child.next < stop && source[child.next]? == some '}' then
                output := output.push
                  { value := '}', sourceStart := child.next, sourceStop := child.next + 1 }
                index := child.next + 1
              else
                index := child.next
              wholeTextGroup := wholeTextGroup ||
                (mode == .math && groupOutputStart == 0)
            else
              output := appendSourceChars source output index commandEnd
              index := commandEnd
          else if source[groupStart]? == some '{' then
            output := appendSourceChars source output index commandEnd
            output := output.push
              { value := '{', sourceStart := groupStart, sourceStop := groupStart + 1 }
            let contentOffset := output.size
            let child := descendTeXRange source (groupStart + 1) stop mode styles .brace
            output := output ++ child.mapped
            tokens := tokens ++ shiftSymbolTokens child.tokens contentOffset
            error? := firstTeXError error? child.error?
            hadEmbeddedMath := hadEmbeddedMath || child.hadEmbeddedMath
            containsIdentifier := containsIdentifier || child.containsIdentifier
            hasOperator := hasOperator || child.hasOperator
            if child.next < stop && source[child.next]? == some '}' then
              output := output.push
                { value := '}', sourceStart := child.next, sourceStop := child.next + 1 }
              index := child.next + 1
            else
              index := child.next
          else
            output := appendSourceChars source output index commandEnd
            index := commandEnd
            if mode == .math && !knownTextCommand && !styledSymbolCommands.contains command &&
                !accentCommands.contains command && !dimensionCommands.contains command &&
                !symbolLetterCommands.contains ("\\" ++ command) then
              hasOperator := hasOperator || mathOperatorCommands.contains command
    else
      let char := source[index]!
      let charStart := output.size
      output := output.push
        { value := char, sourceStart := index, sourceStop := index + 1 }
      if mode == .math && (isAsciiLetter char || isGreekLetter char) then
        tokens := tokens.push
          { value := styledTeXKey styles (String.singleton char)
            start := charStart
            stop := output.size
            styleDepth := styles.length }
        containsIdentifier := true
      else if mode == .text && (isAsciiLetter char || isGreekLetter char) then
        containsIdentifier := true
      if mode == .math && isMathOperatorChar char then
        hasOperator := true
      index := index + 1
    if index ≤ previousIndex then
      panic! "TeX recursive descent failed to advance"
    if previousWholeTextGroup && output.size > previousOutputSize then
      wholeTextGroup := false
  if index < stop then
    error? := firstTeXError error? (some "TeX recursive descent exhausted its scan fuel")
    index := stop
  return {
    mapped := output
    tokens
    hadEmbeddedMath
    containsIdentifier
    hasOperator
    error?
    wholeTextGroup
    next := index
  }

private def normalizeTeX (source : String) : NormalizedTeX := Id.run do
  let sourceChars := source.toList.toArray
  let descended := descendTeXRange sourceChars 0 sourceChars.size .math [] .rangeEnd
  let mapped := descended.mapped
  let chars := mapped.map (·.value)
  return {
    text := String.ofList chars.toList
    chars
    sourceStarts := mapped.map (·.sourceStart)
    sourceStops := mapped.map (·.sourceStop)
    sourceLength := sourceChars.size
    tokens := descended.tokens
    error? := descended.error?
    wholeTextGroup := descended.wholeTextGroup
  }

private def normalizedSourceStart (source : NormalizedTeX) (index : Nat) : Nat :=
  source.sourceStarts[index]?.getD source.sourceLength

private def normalizedSourceStop (source : NormalizedTeX) (stop : Nat) : Nat :=
  if stop == 0 then 0 else source.sourceStops[stop - 1]?.getD source.sourceLength

private structure MathAtomWrapperSpan where
  start : Nat
  groupStart : Nat
  groupStop : Nat

private def mathAtomWrapperSpans (chars : Array Char) : Array MathAtomWrapperSpan := Id.run do
  let mut spans := #[]
  let mut index := 0
  while index < chars.size do
    if chars[index]! == '\\' then
      let mut commandEnd := index + 1
      while commandEnd < chars.size && isAsciiLetter chars[commandEnd]! do
        commandEnd := commandEnd + 1
      if commandEnd > index + 1 then
        let command := charsToString chars (index + 1) commandEnd
        if mathAtomCommands.contains command then
          let groupStart := skipTeXWhitespace chars commandEnd chars.size
          if chars[groupStart]? == some '{' then
            if let some groupStop := matchingBraceEnd chars groupStart then
              spans := spans.push { start := index, groupStart, groupStop }
        index := commandEnd
      else
        index := min chars.size (index + 2)
    else
      index := index + 1
  return spans

private def partiallyIntersectsMathAtomWrapper (start stop : Nat)
    (wrapper : MathAtomWrapperSpan) : Bool :=
  (start < wrapper.start && wrapper.start < stop && stop < wrapper.groupStop) ||
    (wrapper.start < start && start < wrapper.groupStop && wrapper.groupStop < stop)

private def hasExternalIndexAfterWrapper (chars : Array Char) (sourceStop : Nat)
    (wrapper : MathAtomWrapperSpan) : Bool := Id.run do
  let indexStart := skipTeXWhitespace chars wrapper.groupStop sourceStop
  if indexStart >= sourceStop then
    return false
  return chars[indexStart]! == '_' || chars[indexStart]! == '^' || chars[indexStart]! == '['

private def widenMathAtomSourceRange (wrappers : Array MathAtomWrapperSpan)
    (start stop : Nat) :
    Nat × Nat := Id.run do
  let mut widenedStart := start
  let mut widenedStop := stop
  let mut changed := true
  while changed do
    changed := false
    for wrapper in wrappers do
      if wrapper.groupStart < widenedStart && widenedStart < wrapper.groupStop &&
          wrapper.groupStop ≤ widenedStop then
        widenedStart := wrapper.start
        changed := true
      if widenedStart ≤ wrapper.groupStart && wrapper.groupStart < widenedStop &&
          widenedStop < wrapper.groupStop then
        widenedStop := wrapper.groupStop
        changed := true
  return (widenedStart, widenedStop)

private def canonicalizeMathAtomKey (key : String) : String :=
  (normalizeTeX key).text

private def normalizedTeXSlice (source : NormalizedTeX) (start stop : Nat) : NormalizedTeX :=
  let chars := source.chars.extract start stop
  {
    text := String.ofList chars.toList
    chars
    sourceStarts := source.sourceStarts.extract start stop
    sourceStops := source.sourceStops.extract start stop
    sourceLength := source.sourceLength
    tokens := source.tokens.filterMap fun token =>
      if start ≤ token.start && token.stop ≤ stop then
        some { token with start := token.start - start, stop := token.stop - start }
      else
        none
    error? := source.error?
    wholeTextGroup := false
  }

private def tokenizeNormalized (source : NormalizedTeX) : Array SymbolToken :=
  source.tokens

private def tokenize (source : String) : Array SymbolToken := Id.run do
  let normalized := normalizeTeX source
  return (tokenizeNormalized normalized).map fun token =>
    { token with
      start := normalizedSourceStart normalized token.start
      stop := normalizedSourceStop normalized token.stop }

private def addVisibleBinding (visible : Array ScopeBinding) (binding : ScopeBinding) :
    Array ScopeBinding := Id.run do
  let binding := { binding with key := canonicalizeMathAtomKey binding.key }
  let mut visible := visible
  let mut existing? := none
  for index in [:visible.size] do
    if canonicalizeMathAtomKey visible[index]!.key == binding.key then
      existing? := some index
  if let some index := existing? then
    visible := visible.set! index binding
  else
    visible := visible.push binding
  return visible

private def keyPatternE (key : String) : Except String KeyPattern := do
  let key := canonicalizeMathAtomKey key
  let normalized := normalizeTeX key
  if let some error := normalized.error? then
    throw error
  if normalized.wholeTextGroup then
    throw "text groups are prose; use \\mathsf{…}/\\mathbf{…}/… for a symbol"
  let key := normalized.text
  let tokens := tokenizeNormalized normalized
  if tokens.isEmpty then
    throw s!"equation: binding key '{key}' contains no identifier"
  let chars := normalized.chars
  let last := tokens[tokens.size - 1]!
  let mut gaps := #[]
  for index in [:tokens.size - 1] do
    gaps := gaps.push <| charsToString chars tokens[index]!.stop tokens[index + 1]!.start
  let pattern : KeyPattern :=
    { tokens := tokens.map (·.value)
      gaps := gaps
      suffix := charsToString chars last.stop chars.size }
  return pattern

private def matchPattern (source : NormalizedTeX) (tokens : Array SymbolToken)
    (index : Nat) (pattern : KeyPattern) : Option Nat := do
  let chars := source.chars
  if index + pattern.tokens.size > tokens.size then none else do
    for offset in [:pattern.tokens.size] do
      if tokens[index + offset]!.value != pattern.tokens[offset]! then none
    for offset in [:pattern.gaps.size] do
      let left := tokens[index + offset]!
      let right := tokens[index + offset + 1]!
      if charsToString chars left.stop right.start != pattern.gaps[offset]! then none
    let last := tokens[index + pattern.tokens.size - 1]!
    let stop := last.stop + pattern.suffix.length
    if stop > chars.size then none
    if charsToString chars last.stop stop != pattern.suffix then none
    some stop

private def matchSymbolKeyAt? (key : String) (chars : Array Char) (start stop : Nat) :
    Option Nat := do
  let pattern ← (keyPatternE key).toOption
  let source := normalizeTeX (charsToString chars start stop)
  let tokens := tokenizeNormalized source
  if tokens[0]?.map (·.start) != some 0 then
    none
  else
    let normalizedStop ← matchPattern source tokens 0 pattern
    some (start + normalizedSourceStop source normalizedStop)

private def matchSymbolsWith (requireAllBindings : Bool) (lines : List String)
  (bindings : List EquationBinding) : Except String (List EquationMatch) := do
  let bindingArray := bindings.toArray
  let mut patterns := #[]
  let mut normalizedKeys := #[]
  for binding in bindings do
    patterns := patterns.push (← keyPatternE binding.key)
    normalizedKeys := normalizedKeys.push (canonicalizeMathAtomKey binding.key)
  let mut counts := Array.replicate bindings.length 0
  let mut ranges := #[]
  for lineIndex in [:lines.length] do
    let line := lines[lineIndex]!
    let source := normalizeTeX line
    if let some error := source.error? then
      throw error
    let chars := source.chars
    let originalChars := line.toList.toArray
    let wrapperSpans := mathAtomWrapperSpans originalChars
    let tokens := tokenizeNormalized source
    let mut index := 0
    let mut lineRanges : Array EquationMatchSourceRange := #[]
    while index < tokens.size do
      let mut best : Option Nat := none
      for bindingIndex in [:patterns.size] do
        if (matchPattern source tokens index patterns[bindingIndex]!).isSome then
          match best with
          | none => best := some bindingIndex
          | some current =>
            let candidateLength := patterns[bindingIndex]!.tokens.size
            let currentLength := patterns[current]!.tokens.size
            let candidateKeyLength := normalizedKeys[bindingIndex]!.length
            let currentKeyLength := normalizedKeys[current]!.length
            if candidateLength > currentLength ||
                (candidateLength == currentLength &&
                  candidateKeyLength > currentKeyLength) then
              best := some bindingIndex
      match best with
      | none =>
        if tokens[index]!.optional then
          index := index + 1
        else
          throw s!"equation: unbound symbol '{tokens[index]!.value}'"
      | some bindingIndex =>
        let pattern := patterns[bindingIndex]!
        let some stop := matchPattern source tokens index pattern
          | throw "equation: internal symbol match failure"
        let key := bindingArray[bindingIndex]!.key
        let keyEndsInDigit := normalizedKeys[bindingIndex]!.toList.getLast?.any isAsciiDigit
        let nextIsDigit := (chars[stop]?).any isAsciiDigit
        if keyEndsInDigit && nextIsDigit then
          let originalStart := normalizedSourceStart source tokens[index]!.start
          let originalStop := normalizedSourceStop source stop
          let context := charsToString originalChars originalStart
            (min originalChars.size (originalStop + 1))
          throw (s!"equation: binding '{key}' is followed by a digit in '{context}'; brace a multi-digit subscript, e.g. " ++ "x_{10}")
        let mappedStart := normalizedSourceStart source tokens[index]!.start
        let mappedStop := normalizedSourceStop source stop
        let (originalStart, originalStop) :=
          if wrapperSpans.isEmpty then
            (mappedStart, mappedStop)
          else
            widenMathAtomSourceRange wrapperSpans mappedStart mappedStop
        if let some overlapping := lineRanges.find? fun existing =>
            originalStart < existing.matchInfo.stop &&
              existing.matchInfo.start < originalStop then
          let overlappingKey := bindingArray[overlapping.matchInfo.bindingIndex]!.key
          let currentCrossings := wrapperSpans.filter fun wrapper =>
            partiallyIntersectsMathAtomWrapper mappedStart mappedStop wrapper
          let previousCrossings := wrapperSpans.filter fun wrapper =>
            partiallyIntersectsMathAtomWrapper
              overlapping.sourceStart overlapping.sourceStop wrapper
          let currentHasExternalIndex := currentCrossings.any fun wrapper =>
            hasExternalIndexAfterWrapper originalChars mappedStop wrapper
          let previousHasExternalIndex := previousCrossings.any fun wrapper =>
            hasExternalIndexAfterWrapper originalChars overlapping.sourceStop wrapper
          let bindingNames :=
            if !currentCrossings.isEmpty && !previousCrossings.isEmpty then
              if key == overlappingKey then s!"binding `{key}`"
              else s!"bindings `{overlappingKey}` and `{key}`"
            else if !currentCrossings.isEmpty then
              s!"binding `{key}`"
            else if !previousCrossings.isEmpty then
              s!"binding `{overlappingKey}`"
            else
              s!"bindings `{overlappingKey}` and `{key}`"
          let suggestion :=
            if currentHasExternalIndex || previousHasExternalIndex then
              "move the index inside the wrapper"
            else
              "bind the whole wrapped expression, or don't let a binding cross the `\\mathop{…}` boundary"
          throw s!"equation: {bindingNames} partially intersects a math-atom wrapper; {suggestion}"
        let matchInfo : EquationMatch :=
          { lineIndex, start := originalStart, stop := originalStop, bindingIndex }
        ranges := ranges.push matchInfo
        lineRanges := lineRanges.push
          { matchInfo, sourceStart := mappedStart, sourceStop := mappedStop }
        counts := counts.set! bindingIndex (counts[bindingIndex]! + 1)
        index := index + pattern.tokens.size
  if requireAllBindings then
    for bindingIndex in [:counts.size] do
      if counts[bindingIndex]! == 0 then
        throw s!"equation: binding '{bindingArray[bindingIndex]!.key}' matches no symbol"
  return ranges.toList

private def matchSymbolsE (lines : List String) (bindings : List EquationBinding) :
    Except String (List EquationMatch) :=
  matchSymbolsWith true lines bindings

private def matchInlineSymbolsE (source : String) (bindings : List EquationBinding) :
    Except String (List EquationMatch) :=
  matchSymbolsWith false [source] bindings

private def startsAt (chars : Array Char) (index : Nat) (needle : String) : Bool :=
  let needleChars := needle.toList.toArray
  index + needleChars.size ≤ chars.size &&
    charsToString chars index (index + needleChars.size) == needle

private def skipTeXSpaces (chars : Array Char) (index : Nat) : Nat := Id.run do
  let mut index := index
  while index < chars.size && (chars[index]! == ' ' || chars[index]! == '\t') do
    index := index + 1
  return index

private def skipSharedSpacing (chars : Array Char) (start stop : Nat) : Nat := Id.run do
  let mut cursor := start
  let mut skipping := true
  let mut fuel := stop - cursor
  while cursor < stop && skipping && fuel > 0 do
    fuel := fuel - 1
    let previousCursor := cursor
    if isTeXWhitespace chars[cursor]! then
      cursor := cursor + 1
    else if let some spacingStop := skipSpacingCommand? chars cursor stop then
      cursor := spacingStop
    else
      skipping := false
    if skipping && cursor ≤ previousCursor then
      panic! "skipSharedSpacing failed to advance"
  if skipping && cursor < stop then
    panic! "skipSharedSpacing exhausted its scan fuel"
  return cursor

private def texArgumentEnd (chars : Array Char) (index : Nat) : Nat := Id.run do
  if index >= chars.size then return index
  let mut cursor := index
  let mut pendingArguments : Array Nat := #[1]
  let mut fuel := chars.size - index + 1
  while !pendingArguments.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let previousCursor := cursor
    let previousStackSize := pendingArguments.size
    let pending := pendingArguments.back!
    if pending == 0 then
      pendingArguments := pendingArguments.pop
    else
      pendingArguments := pendingArguments.set! (pendingArguments.size - 1) (pending - 1)
      cursor := skipTeXWhitespace chars cursor chars.size
      if cursor >= chars.size then
        pendingArguments := #[]
      else if chars[cursor]! == '{' then
        cursor := (matchingBraceEnd chars cursor).getD (cursor + 1)
      else if chars[cursor]! == '\\' then
        let commandStart := cursor
        let mut commandStop := cursor + 1
        while commandStop < chars.size && isAsciiLetter chars[commandStop]! do
          commandStop := commandStop + 1
        let command := charsToString chars (commandStart + 1) commandStop
        if commandStop == commandStart + 1 then
          cursor := min chars.size (commandStart + 2)
        else
          cursor := commandStop
          if command == "operatorname" && chars[cursor]? == some '*' then
            cursor := cursor + 1
          let arity := texCommandArgumentArity command
          if arity > 0 then
            pendingArguments := pendingArguments.push arity
      else
        cursor := cursor + 1
    if cursor ≤ previousCursor && pendingArguments.size ≥ previousStackSize then
      panic! "texArgumentEnd failed to advance"
  if !pendingArguments.isEmpty then
    panic! "texArgumentEnd exhausted its argument scan fuel"
  return cursor

private def binderRelations : List String :=
  ["\\leqslant", "\\geqslant", "\\subseteq", "\\supseteq", "\\notin", "\\neq",
   "\\leq", "\\geq", "\\subset", "\\supset", "\\ni", "\\ne", "\\le", "\\ge", "\\in",
   "\\mid", ":", "=", "<", ">"]

private def binderRelationAt (chars : Array Char) (index stop : Nat) : Option String := Id.run do
  for relation in binderRelations do
    if startsAt chars index relation then
      let relationLength := relation.toList.length
      if relation.startsWith "\\" && index + relationLength < stop &&
          isAsciiLetter chars[index + relationLength]! then
        continue
      if !relation.startsWith "\\" && index > 0 && chars[index - 1]! == '\\' then
        continue
      return some relation
  return none

private def binderControlSequenceEnd (chars : Array Char) (index stop : Nat) : Nat := Id.run do
  if index + 1 < stop && isAsciiLetter chars[index + 1]! then
    let mut commandEnd := index + 2
    while commandEnd < stop && isAsciiLetter chars[commandEnd]! do
      commandEnd := commandEnd + 1
    return commandEnd
  return min stop (index + 2)

private def binderSegmentEnd (chars : Array Char) (start stop : Nat) : Nat := Id.run do
  let mut depth := 0
  let mut index := start
  let mut fuel := stop - start
  while index < stop && fuel > 0 do
    fuel := fuel - 1
    let previousIndex := index
    if chars[index]! == '{' then
      depth := depth + 1
      index := index + 1
    else if chars[index]! == '}' && depth > 0 then
      depth := depth - 1
      index := index + 1
    else if depth == 0 then
      if (binderRelationAt chars index stop).isSome then
        return index
      else if let some spacingStop := skipSpacingCommand? chars index stop then
        index := spacingStop
      else if chars[index]! == '\\' then
        index := binderControlSequenceEnd chars index stop
      else
        index := index + 1
    else
      index := index + 1
    if index ≤ previousIndex then
      panic! "binderSegmentEnd failed to advance"
  if index < stop then
    panic! "binderSegmentEnd exhausted its scan fuel"
  return stop

private def binderSegmentRange (chars : Array Char) (start stop : Nat) :
    Option (Nat × Nat) := Id.run do
  let mut depth := 0
  let mut index := start
  let mut fuel := stop - start
  let mut firstRelation? : Option (Nat × String) := none
  while index < stop && fuel > 0 do
    fuel := fuel - 1
    let previousIndex := index
    if chars[index]! == '{' then
      depth := depth + 1
      index := index + 1
    else if chars[index]! == '}' && depth > 0 then
      depth := depth - 1
      index := index + 1
    else if depth == 0 then
      if let some relation := binderRelationAt chars index stop then
        match firstRelation? with
        | none =>
          firstRelation? := some (index, relation)
          index := index + relation.length
        | some (firstStart, firstRelation) =>
          if (tokenize (charsToString chars start firstStart)).isEmpty then
            return some (firstStart + firstRelation.length, index)
          else
            return some (start, firstStart)
      else
        if let some spacingStop := skipSpacingCommand? chars index stop then
          index := spacingStop
        else if chars[index]! == '\\' then
          index := binderControlSequenceEnd chars index stop
        else
          index := index + 1
    else
      index := index + 1
    if index ≤ previousIndex then
      panic! "binderSegmentRange failed to advance"
  if index < stop then
    panic! "binderSegmentRange exhausted its scan fuel"
  match firstRelation? with
  | none => return some (start, stop)
  | some (firstStart, _) =>
    if (tokenize (charsToString chars start firstStart)).isEmpty then
      return none
    else
      return some (start, firstStart)

private def quantifierSeparatorAt (chars : Array Char) (index stop : Nat)
    (previousBaselineDigit : Bool) : Bool := Id.run do
  if index >= stop then return false
  return chars[index]! == ',' || chars[index]! == ':' ||
    (chars[index]! == '.' &&
      !(previousBaselineDigit && index + 1 < stop && isAsciiDigit chars[index + 1]!)) ||
    ((startsAt chars index "\\colon") &&
      !(index + 6 < stop && isAsciiLetter chars[index + 6]!)) ||
    ((startsAt chars index "\\mid") &&
      !(index + 4 < stop && isAsciiLetter chars[index + 4]!))

private def quantifierBinderEnd (chars : Array Char) (quantifierStart start stop : Nat) :
    Nat := Id.run do
  let mut outerBraceDepth := 0
  let mut outerNestedSetDepth := 0
  let mut outerParenDepth := 0
  let mut outerBracketDepth := 0
  let mut prefixIndex := 0
  let mut prefixFuel := quantifierStart
  while prefixIndex < quantifierStart && prefixFuel > 0 do
    prefixFuel := prefixFuel - 1
    let previousIndex := prefixIndex
    if startsAt chars prefixIndex "\\{" then
      outerNestedSetDepth := outerNestedSetDepth + 1
      prefixIndex := prefixIndex + 2
    else if startsAt chars prefixIndex "\\}" then
      if outerNestedSetDepth > 0 then outerNestedSetDepth := outerNestedSetDepth - 1
      prefixIndex := prefixIndex + 2
    else if chars[prefixIndex]! == '{' then
      outerBraceDepth := outerBraceDepth + 1
      prefixIndex := prefixIndex + 1
    else if chars[prefixIndex]! == '}' && outerBraceDepth > 0 then
      outerBraceDepth := outerBraceDepth - 1
      prefixIndex := prefixIndex + 1
    else if chars[prefixIndex]! == '(' then
      outerParenDepth := outerParenDepth + 1
      prefixIndex := prefixIndex + 1
    else if chars[prefixIndex]! == ')' && outerParenDepth > 0 then
      outerParenDepth := outerParenDepth - 1
      prefixIndex := prefixIndex + 1
    else if chars[prefixIndex]! == '[' then
      outerBracketDepth := outerBracketDepth + 1
      prefixIndex := prefixIndex + 1
    else if chars[prefixIndex]! == ']' && outerBracketDepth > 0 then
      outerBracketDepth := outerBracketDepth - 1
      prefixIndex := prefixIndex + 1
    else if chars[prefixIndex]! == '\\' then
      prefixIndex := binderControlSequenceEnd chars prefixIndex quantifierStart
    else
      prefixIndex := prefixIndex + 1
    if prefixIndex ≤ previousIndex then
      panic! "quantifierBinderEnd failed to advance through its prefix"
  if prefixIndex < quantifierStart then
    panic! "quantifierBinderEnd exhausted its prefix scan fuel"
  let mut braceDepth := outerBraceDepth
  let mut nestedSetDepth := outerNestedSetDepth
  let mut parenDepth := outerParenDepth
  let mut bracketDepth := outerBracketDepth
  let mut index := start
  let mut fuel := stop - start
  let mut previousBaselineDigit := false
  while index < stop && fuel > 0 do
    fuel := fuel - 1
    let previousIndex := index
    let previousWasDigit := previousBaselineDigit
    previousBaselineDigit := false
    if startsAt chars index "\\{" then
      nestedSetDepth := nestedSetDepth + 1
      index := index + 2
    else if startsAt chars index "\\}" then
      if nestedSetDepth > outerNestedSetDepth then
        nestedSetDepth := nestedSetDepth - 1
      else if nestedSetDepth == outerNestedSetDepth && outerNestedSetDepth > 0 &&
          braceDepth == outerBraceDepth && parenDepth == outerParenDepth &&
          bracketDepth == outerBracketDepth then
        return index
      index := index + 2
    else if chars[index]! == '{' then
      braceDepth := braceDepth + 1
      index := index + 1
    else if chars[index]! == '}' then
      if braceDepth > outerBraceDepth then
        braceDepth := braceDepth - 1
      else if braceDepth == outerBraceDepth && outerBraceDepth > 0 &&
          nestedSetDepth == outerNestedSetDepth && parenDepth == outerParenDepth &&
          bracketDepth == outerBracketDepth then
        return index
      index := index + 1
    else if chars[index]! == '(' then
      parenDepth := parenDepth + 1
      index := index + 1
    else if chars[index]! == ')' then
      if parenDepth > outerParenDepth then
        parenDepth := parenDepth - 1
      else if parenDepth == outerParenDepth && outerParenDepth > 0 &&
          braceDepth == outerBraceDepth && nestedSetDepth == outerNestedSetDepth &&
          bracketDepth == outerBracketDepth then
        return index
      index := index + 1
    else if chars[index]! == '[' then
      bracketDepth := bracketDepth + 1
      index := index + 1
    else if chars[index]! == ']' then
      if bracketDepth > outerBracketDepth then
        bracketDepth := bracketDepth - 1
      else if bracketDepth == outerBracketDepth && outerBracketDepth > 0 &&
          braceDepth == outerBraceDepth && nestedSetDepth == outerNestedSetDepth &&
          parenDepth == outerParenDepth then
        return index
      index := index + 1
    else if braceDepth == outerBraceDepth && nestedSetDepth == outerNestedSetDepth &&
        parenDepth == outerParenDepth && bracketDepth == outerBracketDepth &&
        quantifierSeparatorAt chars index stop previousWasDigit then
      return index
    else if chars[index]! == '_' || chars[index]! == '^' then
      let argumentStart := skipSharedSpacing chars (index + 1) stop
      let argumentStop := texArgumentEnd chars argumentStart
      if argumentStart < stop && argumentStop > argumentStart then
        index := min stop argumentStop
      else
        index := index + 1
    else if chars[index]! == '\\' then
      index := binderControlSequenceEnd chars index stop
    else
      previousBaselineDigit := isAsciiDigit chars[index]!
      index := index + 1
    if index ≤ previousIndex then
      panic! "quantifierBinderEnd failed to advance"
  if index < stop then
    panic! "quantifierBinderEnd exhausted its scan fuel"
  return stop

private def quantifierRelationRanges (chars : Array Char) (start stop : Nat) :
    Array (Nat × Nat) := Id.run do
  let mut braceDepth := 0
  let mut nestedSetDepth := 0
  let mut parenDepth := 0
  let mut bracketDepth := 0
  let mut ranges : Array (Nat × Nat) := #[]
  let mut index := start
  let mut fuel := stop - start
  while index < stop && fuel > 0 do
    fuel := fuel - 1
    let previousIndex := index
    if startsAt chars index "\\{" then
      nestedSetDepth := nestedSetDepth + 1
      index := index + 2
    else if startsAt chars index "\\}" then
      if nestedSetDepth > 0 then nestedSetDepth := nestedSetDepth - 1
      index := index + 2
    else if chars[index]! == '{' then
      braceDepth := braceDepth + 1
      index := index + 1
    else if chars[index]! == '}' && braceDepth > 0 then
      braceDepth := braceDepth - 1
      index := index + 1
    else if chars[index]! == '(' then
      parenDepth := parenDepth + 1
      index := index + 1
    else if chars[index]! == ')' && parenDepth > 0 then
      parenDepth := parenDepth - 1
      index := index + 1
    else if chars[index]! == '[' then
      bracketDepth := bracketDepth + 1
      index := index + 1
    else if chars[index]! == ']' && bracketDepth > 0 then
      bracketDepth := bracketDepth - 1
      index := index + 1
    else if braceDepth == 0 && nestedSetDepth == 0 && parenDepth == 0 &&
        bracketDepth == 0 then
      if let some relation := binderRelationAt chars index stop then
        ranges := ranges.push (index, index + relation.length)
        index := index + relation.length
      else if chars[index]! == '_' || chars[index]! == '^' then
        let argumentStart := skipSharedSpacing chars (index + 1) stop
        let argumentStop := texArgumentEnd chars argumentStart
        if argumentStart < stop && argumentStop > argumentStart then
          index := min stop argumentStop
        else
          index := index + 1
      else if chars[index]! == '\\' then
        index := binderControlSequenceEnd chars index stop
      else
        index := index + 1
    else if chars[index]! == '_' || chars[index]! == '^' then
      let argumentStart := skipSharedSpacing chars (index + 1) stop
      let argumentStop := texArgumentEnd chars argumentStart
      if argumentStart < stop && argumentStop > argumentStart then
        index := min stop argumentStop
      else
        index := index + 1
    else if chars[index]! == '\\' then
      index := binderControlSequenceEnd chars index stop
    else
      index := index + 1
    if index ≤ previousIndex then
      panic! "quantifierRelationRanges failed to advance"
  if index < stop then
    panic! "quantifierRelationRanges exhausted its scan fuel"
  return ranges

private def quantifierKeyExtentMismatchMessage : String :=
  "quantifierSymbolTokenRanges disagreed with the full-equation key match extent"

private def keyPatternCoversSource (key fullText : String) (fullSource : NormalizedTeX)
    (tokens : Array SymbolToken) (expectedStart expectedStop : Nat) :
    Except String Unit := do
  let pattern ← keyPatternE key
  let absoluteTokens := tokenize fullText
  if absoluteTokens.size != tokens.size then
    throw quantifierKeyExtentMismatchMessage
  let mut tokenIndex? := none
  for index in [:absoluteTokens.size] do
    if absoluteTokens[index]!.start == expectedStart then
      tokenIndex? := some index
  let some tokenIndex := tokenIndex? | throw quantifierKeyExtentMismatchMessage
  let some matchedStop := matchPattern fullSource tokens tokenIndex pattern
    | throw quantifierKeyExtentMismatchMessage
  if normalizedSourceStop fullSource matchedStop != expectedStop then
    throw quantifierKeyExtentMismatchMessage
  return ()

private def sliceLocalKeyPatternCoversSource (source : String) : Bool := Id.run do
  let normalized := normalizeTeX source
  let some pattern := (keyPatternE source).toOption | return false
  let tokens := tokenizeNormalized normalized
  return matchPattern normalized tokens 0 pattern == some normalized.chars.size

private def fullEquationKeyExtentMismatchDetected (equation key : String)
    (start stop : Nat) : Bool := Id.run do
  if !sliceLocalKeyPatternCoversSource key then return false
  let normalized := normalizeTeX equation
  let tokens := tokenizeNormalized normalized
  match keyPatternCoversSource key equation normalized tokens start stop with
  | .ok _ => return false
  | .error message => return message == quantifierKeyExtentMismatchMessage

private def quantifierSymbolTokenRanges (chars : Array Char) (start stop : Nat) :
    Array (Nat × Nat) := Id.run do
  let fullText := charsToString chars 0 chars.size
  let fullSource := normalizeTeX fullText
  let fullTokens := tokenizeNormalized fullSource
  let normalized := normalizeTeX (charsToString chars start stop)
  let sourceChars := normalized.chars
  let tokens := tokenizeNormalized normalized
  let mut ranges : Array (Nat × Nat) := #[]
  let mut tokenIndex := 0
  let mut fuel := tokens.size
  while tokenIndex < tokens.size && fuel > 0 do
    fuel := fuel - 1
    let previousTokenIndex := tokenIndex
    let token := tokens[tokenIndex]!
    let mut symbolStop := token.stop
    let mut parsingScripts := true
    let mut scriptFuel := sourceChars.size + 1
    while parsingScripts && scriptFuel > 0 do
      scriptFuel := scriptFuel - 1
      let previousSymbolStop := symbolStop
      let marker := skipSharedSpacing sourceChars symbolStop sourceChars.size
      if marker < sourceChars.size &&
          (sourceChars[marker]! == '_' || sourceChars[marker]! == '^') then
        let argumentStart := skipSharedSpacing sourceChars (marker + 1) sourceChars.size
        let argumentStop := texArgumentEnd sourceChars argumentStart
        if argumentStart < sourceChars.size && argumentStop > argumentStart then
          symbolStop := argumentStop
          let mut tokenFuel := tokens.size - tokenIndex
          while tokenIndex + 1 < tokens.size &&
              tokens[tokenIndex + 1]!.start < symbolStop && tokenFuel > 0 do
            tokenFuel := tokenFuel - 1
            let previousTokenIndex := tokenIndex
            tokenIndex := tokenIndex + 1
            if tokenIndex ≤ previousTokenIndex then
              panic! "quantifierSymbolTokenRanges failed to advance through an index"
          if tokenIndex + 1 < tokens.size &&
              tokens[tokenIndex + 1]!.start < symbolStop then
            panic! "quantifierSymbolTokenRanges exhausted its index token fuel"
        else
          parsingScripts := false
      else if marker < sourceChars.size && sourceChars[marker]! == '\'' then
        let mut primeStop := marker
        let mut primeFuel := sourceChars.size - marker
        while primeStop < sourceChars.size && sourceChars[primeStop]! == '\'' &&
            primeFuel > 0 do
          primeFuel := primeFuel - 1
          let previousPrimeStop := primeStop
          primeStop := primeStop + 1
          if primeStop ≤ previousPrimeStop then
            panic! "quantifierSymbolTokenRanges failed to advance through a prime"
        if primeStop == marker then
          panic! "quantifierSymbolTokenRanges failed to consume a prime"
        symbolStop := primeStop
      else if startsAt sourceChars marker "\\prime" then
        let primeStop := binderControlSequenceEnd sourceChars marker sourceChars.size
        if charsToString sourceChars marker primeStop == "\\prime" then
          symbolStop := primeStop
        else
          parsingScripts := false
      else
        parsingScripts := false
      if parsingScripts && symbolStop ≤ previousSymbolStop then
        panic! "quantifierSymbolTokenRanges failed to advance through an index"
    if parsingScripts then
      panic! "quantifierSymbolTokenRanges exhausted its index scan fuel"
    let tokenStart := normalizedSourceStart normalized token.start
    let tokenStop := normalizedSourceStop normalized symbolStop
    let originalStart := start + tokenStart
    let originalStop := start + tokenStop
    let keySource := charsToString chars originalStart originalStop
    match keyPatternCoversSource keySource fullText fullSource fullTokens
        originalStart originalStop with
    | .ok _ => pure ()
    | .error message => panic! s!"{message}"
    ranges := ranges.push (start + tokenStart, start + tokenStop)
    tokenIndex := tokenIndex + 1
    if tokenIndex ≤ previousTokenIndex then
      panic! "quantifierSymbolTokenRanges failed to advance"
  if tokenIndex < tokens.size then
    panic! "quantifierSymbolTokenRanges exhausted its token scan fuel"
  return ranges

private def quantifierExactSymbolToken? (chars : Array Char) (start stop : Nat) :
    Option (Nat × Nat) := Id.run do
  let ranges := quantifierSymbolTokenRanges chars start stop
  if ranges.size != 1 then return none
  let (symbolStart, symbolStop) := ranges[0]!
  if skipSharedSpacing chars start symbolStart != symbolStart ||
      skipSharedSpacing chars symbolStop stop != stop then
    return none
  return some (symbolStart, symbolStop)

private def quantifierBinderRange (chars : Array Char) (start stop : Nat) :
    Option (Nat × Nat) := Id.run do
  let relations := quantifierRelationRanges chars start stop
  if relations.size >= 2 then
    let (_, firstRelationStop) := relations[0]!
    let (secondRelationStart, _) := relations[1]!
    if let some middleToken :=
        quantifierExactSymbolToken? chars firstRelationStop secondRelationStart then
      return some middleToken
  if relations.size >= 1 then
    let (firstRelationStart, _) := relations[0]!
    if let some prefixToken :=
        quantifierExactSymbolToken? chars start firstRelationStart then
      return some prefixToken
  return (quantifierSymbolTokenRanges chars start stop)[0]?

private def matchingSetBraceEnd (chars : Array Char) (start : Nat) : Option Nat := Id.run do
  let mut braceDepth := 0
  let mut nestedSetDepth := 0
  let mut index := start + 2
  while index + 1 < chars.size do
    if startsAt chars index "\\{" then
      nestedSetDepth := nestedSetDepth + 1
      index := index + 2
    else if startsAt chars index "\\}" then
      if braceDepth == 0 then
        if nestedSetDepth == 0 then return some index
        nestedSetDepth := nestedSetDepth - 1
      index := index + 2
    else if chars[index]! == '{' then
      braceDepth := braceDepth + 1
      index := index + 1
    else if chars[index]! == '}' && braceDepth > 0 then
      braceDepth := braceDepth - 1
      index := index + 1
    else
      index := index + 1
  return none

private def setBuilderHeadEnd (chars : Array Char) (start stop : Nat) :
    Option Nat := Id.run do
  let mut braceDepth := 0
  let mut nestedSetDepth := 0
  let mut parenDepth := 0
  let mut bracketDepth := 0
  let mut hasDomain := false
  let mut index := start
  while index < stop do
    if startsAt chars index "\\{" then
      nestedSetDepth := nestedSetDepth + 1
      index := index + 2
    else if startsAt chars index "\\}" then
      if nestedSetDepth > 0 then nestedSetDepth := nestedSetDepth - 1
      index := index + 2
    else if chars[index]! == '{' then
      braceDepth := braceDepth + 1
      index := index + 1
    else if chars[index]! == '}' && braceDepth > 0 then
      braceDepth := braceDepth - 1
      index := index + 1
    else if chars[index]! == '(' then
      parenDepth := parenDepth + 1
      index := index + 1
    else if chars[index]! == ')' && parenDepth > 0 then
      parenDepth := parenDepth - 1
      index := index + 1
    else if chars[index]! == '[' then
      bracketDepth := bracketDepth + 1
      index := index + 1
    else if chars[index]! == ']' && bracketDepth > 0 then
      bracketDepth := bracketDepth - 1
      index := index + 1
    else if braceDepth == 0 && nestedSetDepth == 0 && parenDepth == 0 &&
        bracketDepth == 0 &&
        ((binderRelationAt chars index stop == some ":") || chars[index]! == '|' ||
          binderRelationAt chars index stop == some "\\mid") then
      return some index
    else if braceDepth == 0 && nestedSetDepth == 0 && parenDepth == 0 &&
        bracketDepth == 0 && binderRelationAt chars index stop == some "\\in" then
      hasDomain := true
      index := index + "\\in".toList.length
    else if chars[index]! == '\\' && index + 1 < stop &&
        !isAsciiLetter chars[index + 1]! then
      index := index + 2
    else
      index := index + 1
  return if hasDomain then some stop else none

private def skipDeclarationSpaces (chars : Array Char) (index : Nat) : Nat := Id.run do
  let mut cursor := index
  let mut skipping := true
  while cursor < chars.size && skipping do
    if chars[cursor]! == ' ' || chars[cursor]! == '\t' ||
        chars[cursor]! == '\n' || chars[cursor]! == '\r' || chars[cursor]! == '~' then
      cursor := cursor + 1
    else if startsAt chars cursor "\\qquad" &&
        !(cursor + 6 < chars.size && isAsciiLetter chars[cursor + 6]!) then
      cursor := cursor + 6
    else if startsAt chars cursor "\\quad" &&
        !(cursor + 5 < chars.size && isAsciiLetter chars[cursor + 5]!) then
      cursor := cursor + 5
    else if startsAt chars cursor "\\," || startsAt chars cursor "\\;" ||
        startsAt chars cursor "\\:" || startsAt chars cursor "\\!" ||
        startsAt chars cursor "\\ " then
      cursor := cursor + 2
    else
      skipping := false
  return cursor

private def setBuilderDeclarationVariables (chars : Array Char) (start stop : Nat) :
    Option (Array (Nat × Nat)) := Id.run do
  let source := charsToString chars start stop
  let declarationChars := source.toList.toArray
  let tokens := tokenize source
  if tokens.isEmpty then return none
  let mut cursor := skipDeclarationSpaces declarationChars 0
  let parenthesized := declarationChars[cursor]? == some '('
  if parenthesized then cursor := skipDeclarationSpaces declarationChars (cursor + 1)
  let mut tokenIndex := 0
  let mut ranges : Array (Nat × Nat) := #[]
  while tokenIndex < tokens.size do
    let token := tokens[tokenIndex]!
    if token.start != cursor then return none
    cursor := token.stop
    tokenIndex := tokenIndex + 1
    let variableStart := token.start
    let mut variableEnd := cursor
    let mut parsingDecorations := true
    while parsingDecorations do
      let nextPart := skipDeclarationSpaces declarationChars cursor
      if declarationChars[nextPart]? == some '_' || declarationChars[nextPart]? == some '^' then
        let argumentStart := skipDeclarationSpaces declarationChars (nextPart + 1)
        if argumentStart >= declarationChars.size then return none
        let argumentStop := texArgumentEnd declarationChars argumentStart
        if argumentStop <= argumentStart then return none
        cursor := argumentStop
        variableEnd := argumentStop
        while tokenIndex < tokens.size && tokens[tokenIndex]!.stop ≤ argumentStop do
          tokenIndex := tokenIndex + 1
        if tokenIndex < tokens.size && tokens[tokenIndex]!.start < argumentStop then return none
      else if declarationChars[nextPart]? == some '\'' then
        cursor := nextPart + 1
        variableEnd := cursor
      else
        cursor := nextPart
        parsingDecorations := false
    ranges := ranges.push (start + variableStart, start + variableEnd)
    cursor := skipDeclarationSpaces declarationChars cursor
    if parenthesized && declarationChars[cursor]? == some ')' then
      cursor := skipDeclarationSpaces declarationChars (cursor + 1)
      return if tokenIndex == tokens.size && cursor == declarationChars.size
        then some ranges else none
    if cursor == declarationChars.size then
      return if !parenthesized && tokenIndex == tokens.size then some ranges else none
    if declarationChars[cursor]? != some ',' then return none
    cursor := skipDeclarationSpaces declarationChars (cursor + 1)
    if tokenIndex >= tokens.size || tokens[tokenIndex]!.start != cursor then return none
  return none

private def setBuilderItemVariableRange (chars : Array Char) (start stop : Nat) :
    Array (Nat × Nat) := Id.run do
  let itemStart := skipDeclarationSpaces chars start
  let itemStop := stop
  let mut braceDepth := 0
  let mut nestedSetDepth := 0
  let mut parenDepth := 0
  let mut bracketDepth := 0
  let mut variableStop := itemStop
  let mut foundDomain := false
  let mut index := itemStart
  while index < itemStop && !foundDomain do
    if startsAt chars index "\\{" then
      nestedSetDepth := nestedSetDepth + 1
      index := index + 2
    else if startsAt chars index "\\}" then
      if nestedSetDepth > 0 then nestedSetDepth := nestedSetDepth - 1
      index := index + 2
    else if chars[index]! == '{' then
      braceDepth := braceDepth + 1
      index := index + 1
    else if chars[index]! == '}' && braceDepth > 0 then
      braceDepth := braceDepth - 1
      index := index + 1
    else if chars[index]! == '(' then
      parenDepth := parenDepth + 1
      index := index + 1
    else if chars[index]! == ')' && parenDepth > 0 then
      parenDepth := parenDepth - 1
      index := index + 1
    else if chars[index]! == '[' then
      bracketDepth := bracketDepth + 1
      index := index + 1
    else if chars[index]! == ']' && bracketDepth > 0 then
      bracketDepth := bracketDepth - 1
      index := index + 1
    else if braceDepth == 0 && nestedSetDepth == 0 && parenDepth == 0 &&
        bracketDepth == 0 && binderRelationAt chars index itemStop == some "\\in" then
      variableStop := index
      foundDomain := true
    else if chars[index]! == '\\' && index + 1 < itemStop &&
        !isAsciiLetter chars[index + 1]! then
      index := index + 2
    else
      index := index + 1
  if itemStart < variableStop then
    return (setBuilderDeclarationVariables chars itemStart variableStop).getD #[]
  return #[]

private def setBuilderVariableRanges (chars : Array Char) (start stop : Nat) :
    Array (Nat × Nat) := Id.run do
  let some headStop := setBuilderHeadEnd chars start stop | return #[]
  let mut ranges := #[]
  let mut itemStart := start
  let mut braceDepth := 0
  let mut nestedSetDepth := 0
  let mut parenDepth := 0
  let mut bracketDepth := 0
  let mut index := start
  while index < headStop do
    if startsAt chars index "\\{" then
      nestedSetDepth := nestedSetDepth + 1
      index := index + 2
    else if startsAt chars index "\\}" then
      if nestedSetDepth > 0 then nestedSetDepth := nestedSetDepth - 1
      index := index + 2
    else if chars[index]! == '{' then
      braceDepth := braceDepth + 1
      index := index + 1
    else if chars[index]! == '}' && braceDepth > 0 then
      braceDepth := braceDepth - 1
      index := index + 1
    else if chars[index]! == '(' then
      parenDepth := parenDepth + 1
      index := index + 1
    else if chars[index]! == ')' && parenDepth > 0 then
      parenDepth := parenDepth - 1
      index := index + 1
    else if chars[index]! == '[' then
      bracketDepth := bracketDepth + 1
      index := index + 1
    else if chars[index]! == ']' && bracketDepth > 0 then
      bracketDepth := bracketDepth - 1
      index := index + 1
    else if braceDepth == 0 && nestedSetDepth == 0 && parenDepth == 0 &&
        bracketDepth == 0 && chars[index]! == ',' &&
        !(index > start && chars[index - 1]! == '\\') then
      ranges := ranges ++ setBuilderItemVariableRange chars itemStart index
      itemStart := index + 1
      index := index + 1
    else if chars[index]! == '\\' && index + 1 < headStop &&
        !isAsciiLetter chars[index + 1]! then
      index := index + 2
    else
      index := index + 1
  ranges := ranges ++ setBuilderItemVariableRange chars itemStart headStop
  return ranges

private def operatorBinderRanges (line : String) : Array (Nat × Nat) := Id.run do
  let chars := line.toList.toArray
  let mut ranges := #[]
  let operators := ["\\sum", "\\prod", "\\min", "\\max", "\\bigcup", "\\bigcap",
    "\\bigvee", "\\bigwedge", "\\operatorname{arg\\,min}", "\\operatorname*{arg\\,min}",
    "\\operatorname{arg\\,max}", "\\operatorname*{arg\\,max}", "\\operatorname{argmin}",
    "\\operatorname*{argmin}", "\\operatorname{argmax}", "\\operatorname*{argmax}",
    "\\mathop{\\mathrm{arg\\,min}}", "\\mathop{\\mathrm{argmin}}",
    "\\mathop{\\mathrm{arg\\,max}}", "\\mathop{\\mathrm{argmax}}", "\\argmin", "\\argmax"]
  for operator in operators do
    let markerSize := operator.toList.length
    let mut index := 0
    while index + markerSize ≤ chars.size do
      if startsAt chars index operator then
        let afterOperator := skipTeXSpaces chars (index + markerSize)
        if chars[afterOperator]? == some '_' then
          let argumentStart := skipTeXSpaces chars (afterOperator + 1)
          let argumentStop := texArgumentEnd chars argumentStart
          let bodyStart := if chars[argumentStart]? == some '{'
            then argumentStart + 1 else argumentStart
          let bodyStop := if chars[argumentStart]? == some '{'
            then max bodyStart (argumentStop - 1) else argumentStop
          if let some (boundStart, boundStop) :=
              binderSegmentRange chars bodyStart bodyStop then
            if boundStart < boundStop then ranges := ranges.push (boundStart, boundStop)
        index := index + markerSize
      else
        index := index + 1
  for marker in ["\\forall", "\\exists"] do
    let markerSize := marker.toList.length
    let mut index := 0
    while index + markerSize ≤ chars.size do
      if startsAt chars index marker then
        let start := skipSharedSpacing chars (index + markerSize) chars.size
        if start < chars.size then
          let groupArgument := chars[start]! == '{'
          let argumentStop := if groupArgument
            then (matchingBraceEnd chars start).getD (start + 1)
            else chars.size
          let bodyStart := if groupArgument then start + 1 else start
          let bodyStop := if groupArgument
            then max bodyStart (argumentStop - 1)
            else argumentStop
          let binderStop := quantifierBinderEnd chars index bodyStart bodyStop
          if let some (boundStart, boundStop) :=
              quantifierBinderRange chars bodyStart binderStop then
            if boundStart < boundStop then ranges := ranges.push (boundStart, boundStop)
        index := index + markerSize
      else
        index := index + 1
  return ranges

private def setBuilderBinderRanges (line : String) : Array (Nat × Nat) := Id.run do
  let chars := line.toList.toArray
  let mut ranges := #[]
  let mut index := 0
  while index + 1 < chars.size do
    if startsAt chars index "\\{" then
      let start := index + 2
      match matchingSetBraceEnd chars index with
      | some stop =>
        ranges := ranges ++ setBuilderVariableRanges chars start stop
        index := index + 2
      | none => index := index + 2
    else
      index := index + 1
  return ranges

private def binderVariableRanges (line : String) : Array (Nat × Nat) :=
  operatorBinderRanges line ++ setBuilderBinderRanges line

private def occursInBinder (line : String) (matchInfo : EquationMatch) : Bool := Id.run do
  let occursInOperatorBinder := (operatorBinderRanges line).any fun range =>
    range.1 ≤ matchInfo.start && matchInfo.stop ≤ range.2
  let occursInSetBuilderBinder := (setBuilderBinderRanges line).any fun range =>
    matchInfo.start == range.1 && matchInfo.stop ≤ range.2
  return occursInOperatorBinder || occursInSetBuilderBinder

private def occursInArrayOrSubscript (line : String) (matchInfo : EquationMatch) : Bool := Id.run do
  let chars := line.toList.toArray
  let mut bracketDepth := 0
  for index in [:matchInfo.start] do
    if chars[index]! == '[' then bracketDepth := bracketDepth + 1
    else if chars[index]! == ']' && bracketDepth > 0 then bracketDepth := bracketDepth - 1
  if bracketDepth > 0 then return true
  let mut index := 0
  while index < matchInfo.start do
    if chars[index]! == '_' then
      let argumentStart := skipTeXSpaces chars (index + 1)
      let argumentStop := texArgumentEnd chars argumentStart
      if argumentStart ≤ matchInfo.start && matchInfo.stop ≤ argumentStop then
        return true
      index := max (index + 1) argumentStop
    else
      index := index + 1
  return false

private def skipDefinitionSpacing (chars : Array Char) (start : Nat) : Nat := Id.run do
  let mut cursor := start
  let mut advancing := true
  while advancing do
    let spacedStop := skipSharedSpacing chars cursor chars.size
    if spacedStop > cursor then
      cursor := spacedStop
    else if chars[cursor]? == some '&' then
      cursor := cursor + 1
    else
      advancing := false
  return cursor

private def skipDefinitionWhitespace (chars : Array Char) (start : Nat) : Nat := Id.run do
  let mut cursor := start
  while cursor < chars.size &&
      (chars[cursor]! == ' ' || chars[cursor]! == '\t' ||
        chars[cursor]! == '\n' || chars[cursor]! == '\r') do
    cursor := cursor + 1
  return cursor

private def skipDefinitionHeadSpacing (chars : Array Char) (start : Nat) : Nat := Id.run do
  return skipDefinitionSpacing chars start

private def matchingBracketEnd (chars : Array Char) (start stop : Nat) : Nat := Id.run do
  if chars[start]? != some '[' then return start
  let mut depth := 0
  let mut cursor := start
  while cursor < stop do
    if chars[cursor]! == '[' then
      depth := depth + 1
    else if chars[cursor]! == ']' && depth > 0 then
      depth := depth - 1
      if depth == 0 then return cursor + 1
    cursor := cursor + 1
  return stop

private def skipDefinitionIndices (chars : Array Char) (start stop : Nat) : Nat := Id.run do
  let mut cursor := skipDefinitionSpacing chars start
  let mut advancing := true
  while advancing do
    advancing := false
    if cursor < stop && chars[cursor]! == '[' then
      cursor := matchingBracketEnd chars cursor stop
      advancing := true
    else if cursor < stop && chars[cursor]! == '_' then
      let argumentStart := skipDefinitionSpacing chars (cursor + 1)
      let argumentStop := texArgumentEnd chars argumentStart
      if argumentStart < argumentStop then
        cursor := argumentStop
        advancing := true
    cursor := skipDefinitionSpacing chars cursor
  return cursor

private def matchingParenEnd (chars : Array Char) (start stop : Nat) : Nat := Id.run do
  if chars[start]? != some '(' then return start
  let mut depth := 0
  let mut braces := 0
  let mut cursor := start
  while cursor < stop do
    if chars[cursor]! == '{' then
      braces := braces + 1
    else if chars[cursor]! == '}' && braces > 0 then
      braces := braces - 1
    else if braces == 0 && chars[cursor]! == '(' then
      depth := depth + 1
    else if braces == 0 && chars[cursor]! == ')' && depth > 0 then
      depth := depth - 1
      if depth == 0 then return cursor + 1
    cursor := cursor + 1
  return stop

private def tupleMembers (chars : Array Char) (start stop : Nat) :
    Array (Nat × Nat) := Id.run do
  let mut ranges := #[]
  let mut braces := 0
  let mut parens := 0
  let mut brackets := 0
  let mut itemStart := start + 1
  let mut cursor := start + 1
  while cursor + 1 < stop do
    if chars[cursor]! == '{' then
      braces := braces + 1
    else if chars[cursor]! == '}' && braces > 0 then
      braces := braces - 1
    else if braces == 0 && chars[cursor]! == '(' then
      parens := parens + 1
    else if braces == 0 && chars[cursor]! == ')' && parens > 0 then
      parens := parens - 1
    else if braces == 0 && chars[cursor]! == '[' then
      brackets := brackets + 1
    else if braces == 0 && chars[cursor]! == ']' && brackets > 0 then
      brackets := brackets - 1
    else if braces == 0 && parens == 0 && brackets == 0 && chars[cursor]! == ',' then
      ranges := ranges.push (itemStart, cursor)
      itemStart := cursor + 1
    cursor := cursor + 1
  ranges := ranges.push (itemStart, stop - 1)
  return ranges

private def tupleMemberStartsDefinition (key : String) (chars : Array Char)
    (start stop : Nat) : Bool := Id.run do
  let headStart := skipDefinitionSpacing chars start
  let some keyEnd := matchSymbolKeyAt? key chars headStart stop | return false
  let headEnd := skipDefinitionIndices chars keyEnd stop
  return skipDefinitionSpacing chars headEnd == stop

private def startsDefinitionAt (key : String) (chars : Array Char) (rowStart : Nat) : Bool := Id.run do
  let rowStart := skipDefinitionHeadSpacing chars rowStart
  if chars[rowStart]? == some '(' then
    let tupleStop := matchingParenEnd chars rowStart chars.size
    if tupleStop ≤ rowStart + 1 then return false
    let equalsStart := skipDefinitionSpacing chars tupleStop
    if !startsAt chars equalsStart "=" then return false
    return (tupleMembers chars rowStart tupleStop).any fun (start, stop) =>
      tupleMemberStartsDefinition key chars start stop
  let some keyEnd := matchSymbolKeyAt? key chars rowStart chars.size | return false
  let headEnd := skipDefinitionIndices chars keyEnd chars.size
  let equalsStart := skipDefinitionSpacing chars headEnd
  return startsAt chars equalsStart "="

private def startsDefinition (key line : String) : Bool := Id.run do
  let chars := (normalizeTeX line).chars
  let mut rowStarts := #[0]
  let mut environmentDepth := 0
  let mut braceDepth := 0
  let mut index := 0
  while index < chars.size do
    if startsAt chars index "\\{" || startsAt chars index "\\}" then
      index := index + 2
    else if braceDepth == 0 && startsAt chars index "\\begin{" then
      let environmentNameStart := index + 6
      match matchingBraceEnd chars environmentNameStart with
      | some environmentEnd =>
        environmentDepth := environmentDepth + 1
        let mut rowStart := skipDefinitionHeadSpacing chars environmentEnd
        while chars[rowStart]? == some '{' do
          let argumentEnd := (matchingBraceEnd chars rowStart).getD (rowStart + 1)
          rowStart := skipDefinitionHeadSpacing chars argumentEnd
        rowStarts := rowStarts.push rowStart
        index := environmentEnd
      | none => index := index + 1
    else if braceDepth == 0 && startsAt chars index "\\end{" then
      let environmentNameStart := index + 4
      match matchingBraceEnd chars environmentNameStart with
      | some environmentEnd =>
        environmentDepth := environmentDepth - min environmentDepth 1
        index := environmentEnd
      | none => index := index + 1
    else if startsAt chars index "\\\\" then
      if braceDepth == 0 && environmentDepth == 1 then
        rowStarts := rowStarts.push (index + 2)
      index := index + 2
    else
      if chars[index]! == '{' then
        braceDepth := braceDepth + 1
      else if chars[index]! == '}' && braceDepth > 0 then
        braceDepth := braceDepth - 1
      index := index + 1
  for rowStart in rowStarts do
    if startsDefinitionAt key chars rowStart then return true
  return false

private def checkBindingKinds (lines : List String) (bindings : List EquationBinding)
    (ranges : List EquationMatch) : Except String Unit := do
  for bindingIndex in [:bindings.length] do
    let binding := bindings[bindingIndex]!
    let occurrences := ranges.filter (·.bindingIndex == bindingIndex)
    match binding.target with
    | .bound _ =>
      if !(occurrences.any fun matchInfo =>
          occursInBinder lines[matchInfo.lineIndex]! matchInfo) then
        throw s!"equation: '{binding.key}' is bound but no ∑/min/set-builder/∀ binds it; bind it to a plane, api, ref, index or def"
    | .index _ =>
      if !occurrences.all fun matchInfo =>
          occursInArrayOrSubscript lines[matchInfo.lineIndex]! matchInfo then
        throw s!"equation: '{binding.key}' is index but not every occurrence is inside [...] or a _ subscript; bind it to a plane, api, ref or def"
    | .definition _ =>
      if !lines.any (startsDefinition binding.key) then
        throw s!"equation: '{binding.key}' is def but is not a symbol on the left of an equation definition; bind it to a plane, api, ref or oneOf"
    | _ => pure ()

private def checkEquationBindings (lines : List String) (bindings : List EquationBinding) :
    Except String (List EquationMatch) := do
  let ranges ← matchSymbolsE lines bindings
  checkBindingKinds lines bindings ranges
  return ranges

private def parseDescription (raw : String) : DocElabM String := do
  let json ← match Json.parse raw with
    | .ok json => pure json
    | .error error => throwError s!"equation: invalid quoted description: {error}"
  match fromJson? (α := String) json with
  | .ok description => pure description
  | .error error => throwError s!"equation: invalid quoted description: {error}"

private def splitOneOfAlternatives (source : String) : Array String := Id.run do
  let chars := source.toList.toArray
  let mut alternatives := #[]
  let mut start := 0
  let mut inQuotes := false
  let mut escaped := false
  for index in [:chars.size] do
    let char := chars[index]!
    if inQuotes && escaped then
      escaped := false
    else if inQuotes && char == '\\' then
      escaped := true
    else if char == '"' then
      inQuotes := !inQuotes
    else if char == '|' && !inQuotes then
      alternatives := alternatives.push (charsToString chars start index)
      start := index + 1
  return alternatives.push (charsToString chars start chars.size)

section LinkedEquationBindingChecks

#guard (splitOneOfAlternatives r##"api X "solve for |x|" | api Y"##).map
    (·.trimAscii.toString) == #["api X \"solve for |x|\"", "api Y"]
#guard (splitOneOfAlternatives r##"api X "solve for |x|""##).size == 1

end LinkedEquationBindingChecks

private def parseResolvedTarget (resolver : Resolver) (bindingKey raw : String) :
    DocElabM Target := do
  let words := (raw.splitOn " ").filter fun word => !word.isEmpty
  match words with
  | "ref" :: tag :: descriptionParts =>
    pure <| .domain sectionDomain tag
      (← parseDescription (String.intercalate " " descriptionParts))
  | "eq" :: [sectionTag] => pure <| .equation sectionTag bindingKey bindingKey
  | "eq" :: _ => throwError "equation: eq requires exactly one section tag"
  | kind :: args =>
    let args ← if kind == "api" then
      match args with
      | [_] => pure args
      | rawDecl :: labelParts =>
        pure [rawDecl, ← parseDescription (String.intercalate " " labelParts)]
      | [] => pure args
    else
      pure args
    match ← resolver.resolve kind args with
    | some target => pure target
    | none => throwError s!"equation: malformed binding target '{raw}'"
  | [] => throwError s!"equation: malformed binding target '{raw}'"

private def parseBinding (resolver : Resolver) (line : String) : DocElabM EquationBinding := do
  let line := ((line.splitOn " -- TODO(audit)").head!).trimAscii.copy
  let parts := line.splitOn " = "
  if parts.length < 2 then
    throwError s!"equation: malformed binding '{line}'; expected '<symbol> = <kind> <args>'"
  let key := canonicalizeMathAtomKey parts[0]!.trimAscii.copy
  let rhs := String.intercalate " = " (parts.drop 1) |>.trimAscii.copy
  if key.isEmpty then throwError "equation: binding has an empty symbol key"
  let words := (rhs.splitOn " ").filter fun word => !word.isEmpty
  let target ← match words with
    | "oneOf" :: _ =>
      let alternatives := (splitOneOfAlternatives (rhs.drop 6).toString).toList
        |>.map (fun alternative => alternative.trimAscii.copy)
      if alternatives.length < 2 then
        throwError "equation: oneOf requires at least two alternatives"
      let mut targets := []
      for alternative in alternatives do
        let kind := ((alternative.splitOn " ").filter fun word => !word.isEmpty).headD ""
        if !["plane", "api", "kind", "ref", "eq"].contains kind then
          throwError s!"equation: oneOf alternative must be a plane, api, kind, ref or eq binding: '{alternative}'"
        targets := targets ++ [← parseResolvedTarget resolver key alternative]
      pure <| .oneOf targets
    | "bound" :: descriptionParts => do
      let rawDescription := String.intercalate " " descriptionParts
      pure <| .bound (← parseDescription rawDescription)
    | "index" :: descriptionParts => do
      let rawDescription := String.intercalate " " descriptionParts
      pure <| .index (← parseDescription rawDescription)
    | "def" :: descriptionParts => do
      let rawDescription := String.intercalate " " descriptionParts
      pure <| .definition (← parseDescription rawDescription)
    | _ :: _ => pure <| .target (← parseResolvedTarget resolver key rhs)
    | [] => throwError s!"equation: malformed binding target '{rhs}'"
  return ⟨key, target⟩

private def nonemptyInline (inl : VersoInline) : Bool :=
  match inl.view with
  | .text text => !text.getVersoText.isEmpty
  | .linebreak _ => false
  | _ => true

private def nonempty (block : VersoBlock) : Bool :=
  match ParaView.of block with
  | some paragraph => paragraph.content.any nonemptyInline
  | none => true

private def codeBlockText (block : VersoBlock) (description : String) : DocElabM String := do
  let some view := CodeBlockView.of block
    | throwErrorAt block s!"equation: expected {description} as an anonymous code block"
  if view.name?.isSome then
    throwErrorAt block s!"equation: expected {description} as an anonymous code block"
  return view.content.getVersoCodeBlock.trimAsciiEnd.copy

private def frameKey (frame : PartFrame) : DocElabM String := do
  let some pos := frame.rangeSyntax.getPos?
    | throwError "equation: section has no source position"
  pure s!"{(← getEnv).mainModule}:{pos.byteIdx}"

private def currentFrameKey : DocElabM String := do
  frameKey (← readThe PartElabM.State).partContext.toPartFrame

private partial def firstStringLiteral (stx : Syntax) : Option String := do
  if let some value := Syntax.isStrLit? stx then
    return value
  for child in stx.getArgs do
    if let some value := firstStringLiteral child then
      return value
  none

private partial def hasTagIdentifier (stx : Syntax) : Bool :=
  match stx with
  | .ident _ _ `tag _ => true
  | _ => stx.getArgs.any hasTagIdentifier

private partial def findMetadataTag (stx : Syntax) : Option String := do
  if stx.getKind == `Lean.Parser.Term.structInstField && hasTagIdentifier stx then
    if let some tag := firstStringLiteral stx then
      return tag
  for child in stx.getArgs do
    if let some tag := findMetadataTag child then
      return tag
  none

private def currentSectionTag? : DocElabM (Option String) := do
  let context := (← readThe PartElabM.State).partContext
  let frames := (context.parents.push context.toPartFrame).reverse
  for frame in frames do
    if let some metadata := frame.metadata then
      if let some tag := findMetadataTag metadata.raw then
        return some tag
  pure none

private def currentEquationKey (block : VersoBlock) : DocElabM String := do
  let some pos := block.raw.getPos?
    | throwErrorAt block "equation: block has no source position"
  pure s!"{(← getEnv).mainModule}:{pos.byteIdx}"

private def targetIsSectionRef : Target → Bool
  | .domain domain .. => domain == sectionDomain
  | _ => false

private def bindingHasSectionRef : BindingTarget → Bool
  | .target target => targetIsSectionRef target
  | .oneOf targets => targets.any targetIsSectionRef
  | _ => false

private def registerBindings (bindings : List ScopeBinding) : DocElabM Unit := do
  let frameKey ← currentFrameKey
  modifyEnv fun env => scopeRegistry.addEntry env ⟨frameKey, bindings⟩

private def visibleBindings : DocElabM (Array ScopeBinding) := do
  let context := (← readThe PartElabM.State).partContext
  let mut frames ← context.parents.mapM frameKey
  frames := frames.push (← frameKey context.toPartFrame)
  let registrations := scopeRegistry.getState (← getEnv)
  let mut result := #[]
  for key in frames do
    for registration in registrations do
      if registration.frameKey == key then
        for binding in registration.bindings do
          result := addVisibleBinding result binding
  pure result

/-- Indent a line, or end the previous one with `=`, to continue the same display. -/
def splitEquationLines (tex : String) : Array String := Id.run do
  let mut lines := #[]
  let mut current := #[]
  let mut environmentDepth := 0
  let mut previousLine : Option String := none
  for rawLine in tex.splitOn "\n" do
    let isIndented := rawLine != rawLine.trimAsciiStart.copy
    let line := rawLine.trimAscii.copy
    if !line.isEmpty then
      let begins := (line.splitOn "\\begin{").length - 1
      let ends := (line.splitOn "\\end{").length - 1
      let continues := isIndented || previousLine.any (·.endsWith "=") ||
        environmentDepth > 0
      if current.isEmpty then
        current := #[line]
      else if continues then
        current := current.push line
      else
        lines := lines.push (String.intercalate "\n" current.toList)
        current := #[line]
      if begins > 0 || environmentDepth > 0 then
        environmentDepth := environmentDepth + begins
        environmentDepth := environmentDepth - min environmentDepth ends
      previousLine := some line
  if !current.isEmpty then
    lines := lines.push (String.intercalate "\n" current.toList)
  return lines

section LinkedEquationGroupingChecks

private def stage3Tex := r##"\mathtt{s0}[t] =
\sigma^0(\mathtt{ndvi}[t], \mathtt{r\_eff}[t]; \mathtt{a},\mathtt{b},\mathtt{c},\mathtt{d})
\mathtt{sm}[t] =
\operatorname{invert}(\mathtt{r\_eff}[t],\mathtt{clay})"##

private def stage1sTex := r##"\mathtt{sm}[i,j] =
\begin{cases}
\dfrac{\bigl(G * (v\cdot\mathtt{sm\_src})\bigr)[\mathtt{smap\_rs}[i,j],\mathtt{smap\_cs}[i,j]]}
      {\bigl(G*v\bigr)[\mathtt{smap\_rs}[i,j],\mathtt{smap\_cs}[i,j]]},
  & \substack{\mathtt{smap\_valid}[i,j]\text{ and}\\
      \text{the source cell is in the crop}},\\
\mathrm{NaN}, & \text{otherwise.}
\end{cases}"##

private def stage2ValidityTex := r##"w_k \in \{0,1\},\quad w_k=1 \iff \mathtt{ndvi}[t_k]>0,\ 0<\mathtt{sm}[t_k]<\mathtt{smBox.hi},
\qquad |\mathtt{s0}[t_k]|<10^6,\ |\mathtt{clay}|<10^6"##

private def ch03EquationTex := r##"\sigma^0 \;=\; \underbrace{(\text{volume term})}_{\text{vegetation scattering}}
   \;+\; \underbrace{e^{-2\mathtt{b}\mathtt{ndvi}}\,\mathtt{c}\,r}_{\text{two-way-attenuated soil term}}
   \;+\; \underbrace{\mathtt{d}}_{\text{static floor}}"##

private def stage3Lines := splitEquationLines stage3Tex
#guard stage3Lines.size == 2
#guard (stage3Lines[0]!.splitOn "\\sigma^0").length > 1
#guard (stage3Lines[1]!.splitOn "\\operatorname{invert}").length > 1
#guard (splitEquationLines stage1sTex).size == 1
#guard (splitEquationLines stage2ValidityTex).size == 2
#guard (splitEquationLines ch03EquationTex).size == 1

end LinkedEquationGroupingChecks

section LinkedEquationEndToEndChecks

private def equationCheck (tex : String) (bindings : List (String × BindingTarget)) :
    Except String Unit := do
  let equationBindings := bindings.map fun (key, target) =>
    { key := key, target := target : EquationBinding }
  let _ ← checkEquationBindings (splitEquationLines tex).toList equationBindings
  return ()

private def equationCheckSucceeds (tex : String) (bindings : List (String × BindingTarget)) :
    Bool :=
  match equationCheck tex bindings with
  | .ok _ => true
  | .error _ => false

private def equationCheckFailsWith (tex : String) (bindings : List (String × BindingTarget))
    (messageFragment : String) : Bool :=
  match equationCheck tex bindings with
  | .ok _ => false
  | .error message => (message.splitOn messageFragment).length > 1

private def testEquationTarget : BindingTarget := .target (.url "#" "t")

private def matchedVisibleTarget? (visible : Array ScopeBinding) (source : String)
    (inline : Bool) : Option BindingTarget := do
  let bindings := visible.toList.map fun binding =>
    { key := binding.key, target := binding.target : EquationBinding }
  let foundMatches ← if inline then (matchInlineSymbolsE source bindings).toOption
    else (matchSymbolsE [source] bindings).toOption
  let matchInfo ← foundMatches.head?
  (bindings[matchInfo.bindingIndex]?).map (·.target)

#guard
  let parent : ScopeBinding := {
    key := r##"\hat{x}"##
    target := .target (.url "parent" "parent")
  }
  let child : ScopeBinding := {
    key := r##"\hat x"##
    target := .target (.url "child" "child")
  }
  let visible := addVisibleBinding (addVisibleBinding #[] parent) child
  visible.size == 1 &&
    visible[0]!.key == r##"\hat{x}"## &&
    matchedVisibleTarget? visible r##"\hat x"## true == some child.target &&
    matchedVisibleTarget? visible r##"\hat x"## false == some child.target

private def windowAverageSetBuilder :=
  r##"V_t=\{j : -h\le j\le h,\ \mathtt{sm\_acquisitions}[t+j]\text{ is not NaN}\}"##

#guard equationCheckSucceeds windowAverageSetBuilder
  [("j", .bound "local window offset"),
   ("h", testEquationTarget),
   ("V_t", .definition "window average"),
   ("t", .index "time index"),
   (r##"\mathtt{sm\_acquisitions}"##, testEquationTarget)]

#guard equationCheckFailsWith windowAverageSetBuilder
  [("j", .bound "local window offset"),
   ("h", .bound "window half-width"),
   ("V_t", .definition "window average"),
   ("t", .index "time index"),
   (r##"\mathtt{sm\_acquisitions}"##, testEquationTarget)]
  "is bound but no"

#guard equationCheckFailsWith "x=α" [("x", testEquationTarget)] "unbound symbol 'α'"
#guard equationCheckSucceeds "x=α" [("x", testEquationTarget), ("α", testEquationTarget)]
#guard letterlikeCommands.all fun command =>
  equationCheckFailsWith ("x=" ++ command) [("x", testEquationTarget)] "unbound symbol" &&
  equationCheckSucceeds ("x=" ++ command)
    [("x", testEquationTarget), (command, testEquationTarget)] &&
  equationCheckFailsWith ("x=\\boldsymbol{" ++ command ++ "}")
    [("x", testEquationTarget)] "unbound symbol" &&
  equationCheckSucceeds ("x=\\boldsymbol{" ++ command ++ "}")
    [("x", testEquationTarget),
     ("\\boldsymbol{" ++ command ++ "}", testEquationTarget)]
#guard equationCheckSucceeds r##"x_{\textit{in situ}} + x_{\textit{insitu}}"##
  [(r##"x_{\textit{in situ}}"##, testEquationTarget),
   (r##"x_{\textit{insitu}}"##, testEquationTarget)]

private def accentCommandNames :=
  ["\\hat", "\\bar", "\\tilde", "\\dot", "\\ddot", "\\vec", "\\check", "\\breve",
   "\\overline", "\\widehat", "\\widetilde"]

#guard accentCommandNames.all fun command =>
  equationCheckSucceeds (command ++ " x = 1") [(command ++ "{x}", testEquationTarget)] &&
  equationCheckSucceeds (command ++ "{x} = 1") [(command ++ " x", testEquationTarget)] &&
  (normalizeTeX (command ++ " x")).text == (normalizeTeX (command ++ "{x}")).text

#guard equationCheckFailsWith "x=1" [("\\hat{x}", testEquationTarget)] "unbound symbol 'x'"
#guard equationCheckFailsWith "\\hat x=1" [("x", testEquationTarget)] "unbound symbol '\\hat{x}'"
#guard equationCheckSucceeds "\\hat x=1"
  [("\\hat{x}", .definition "accented symbol")]
#guard equationCheckSucceeds r##"\hat\alpha {x}"##
  [(r##"\hat{\alpha}"##, testEquationTarget), ("x", testEquationTarget)]

private def styledGreekWrappers :=
  ["\\mathbf", "\\boldsymbol", "\\mathit", "\\mathsf", "\\mathcal", "\\mathbb", "\\mathrm"]

#guard styledGreekWrappers.all fun wrapper =>
  equationCheckFailsWith ("x=" ++ wrapper ++ "{α}") [("x", testEquationTarget)] "unbound symbol" &&
  equationCheckFailsWith ("x=" ++ wrapper ++ "{\\alpha}")
    [("x", testEquationTarget)] "unbound symbol" &&
  equationCheckSucceeds ("x=" ++ wrapper ++ "{α}")
    [("x", testEquationTarget), (wrapper ++ "{α}", testEquationTarget)] &&
  equationCheckSucceeds ("x=" ++ wrapper ++ "{\\alpha}")
    [("x", testEquationTarget), (wrapper ++ "{\\alpha}", testEquationTarget)]

#guard (normalizeTeX r##"\boldsymbol {\alpha}"##).text ==
  (normalizeTeX r##"\boldsymbol{\alpha}"##).text
#guard (normalizeTeX r##"\boldsymbol {\hat x}"##).text ==
  (normalizeTeX r##"\boldsymbol{\hat{x}}"##).text
#guard equationCheckSucceeds r##"x=\boldsymbol {\hat x}"##
  [("x", testEquationTarget), (r##"\boldsymbol{\hat{x}}"##, testEquationTarget)]
#guard equationCheckSucceeds r##"\hat{\boldsymbol {\alpha}}=1"##
  [(r##"\hat{\boldsymbol {\alpha}}"##, testEquationTarget)]
#guard equationCheckSucceeds r##"\hat{\boldsymbol {\alpha}}=1"##
  [(r##"\hat{\boldsymbol{\alpha}}"##, testEquationTarget)]
#guard equationCheckSucceeds r##"x_{\mathbf {1}}=1"##
  [(r##"x_{\mathbf{1}}"##, testEquationTarget)]
#guard equationCheckSucceeds r##"x_{\alpha  i}=1"##
  [(r##"x_{\alpha i}"##, testEquationTarget)]
private def controlWordWhitespaceMatch (source : String) : Bool :=
  (matchSymbolKeyAt? r##"x_{\alpha i}"## source.toList.toArray 0 source.length).isSome

#guard controlWordWhitespaceMatch ("x_{\\alpha" ++ "\t" ++ "i}=1")
#guard controlWordWhitespaceMatch ("x_{\\alpha" ++ "\n" ++ "i}=1")
#guard (normalizeTeX r##"x_{\alpha}"##).text !=
  (normalizeTeX r##"x_{\alpha i}"##).text
#guard equationCheckFailsWith r##"x_{\alpha i}=1"## [(r##"x_{\alpha}"##, testEquationTarget)]
  "unbound symbol"
#guard textGroupCommands.all fun command =>
  (normalizeTeX ("\\" ++ command ++ "{in   situ}")).text == "\\" ++ command ++ "{in situ}"
#guard (normalizeTeX ("x_{\\textit{in" ++ "\t" ++ "  situ}}")).text ==
  r##"x_{\textit{in situ}}"##
#guard (normalizeTeX ("x_{\\textit{in" ++ "\n" ++ "  situ}}")).text ==
  r##"x_{\textit{in situ}}"##
#guard mathStyleCommands.all fun command =>
  equationCheckSucceeds ("x=\\" ++ command ++ "{R}")
    [("x", testEquationTarget), ("\\" ++ command ++ "{R}", testEquationTarget)]
#guard equationCheckSucceeds r##"x=\textbf{otherwise}"## [("x", testEquationTarget)]
#guard equationCheckSucceeds r##"x=\textsf{R}"## [("x", testEquationTarget)]
#guard equationCheckFailsWith "x=1" [(r##"\text{R}"##, testEquationTarget)]
  "text groups are prose; use"
#guard equationCheckFailsWith "x=1" [(r##"\mbox{R}"##, testEquationTarget)]
  "text groups are prose; use"
#guard equationCheckFailsWith "x=1" [(r##"\textnormal{R}"##, testEquationTarget)]
  "text groups are prose; use"
#guard equationCheckFailsWith "x=1" [(r##"\textmd{R}"##, testEquationTarget)]
  "text groups are prose; use"
#guard equationCheckFailsWith "x=1" [(r##"\textup{R}"##, testEquationTarget)]
  "text groups are prose; use"
#guard equationCheckFailsWith "x=1" [(r##"\emph{R}"##, testEquationTarget)]
  "text groups are prose; use"
#guard equationCheckFailsWith "x=1" [(r##"\textrm{R}"##, testEquationTarget)]
  "text groups are prose; use"
#guard equationCheckFailsWith "x=1" [(r##"\textsf{R}"##, testEquationTarget)]
  "text groups are prose; use"
#guard equationCheckFailsWith "x=1" [(r##"\texttt{R}"##, testEquationTarget)]
  "text groups are prose; use"
#guard equationCheckFailsWith "x=1" [(r##"\textbf{R}"##, testEquationTarget)]
  "text groups are prose; use"
#guard equationCheckFailsWith "x=1" [(r##"\textit{R}"##, testEquationTarget)]
  "text groups are prose; use"
#guard equationCheckFailsWith r##"x=\mathsf{R}"## [("x", testEquationTarget)]
  "unbound symbol"
#guard equationCheckSucceeds r##"x=\mathsf{R}"##
  [("x", testEquationTarget), (r##"\mathsf{R}"##, testEquationTarget)]
#guard equationCheckFailsWith r##"x=\textfoo{x}"## [("x", testEquationTarget)]
  "unknown text command '\\textfoo'"
#guard equationCheckSucceeds r##"x=3\,\textrm{m/s}"## [("x", testEquationTarget)]
#guard equationCheckSucceeds r##"x=3\,\textup{m/s}"## [("x", testEquationTarget)]
#guard equationCheckSucceeds r##"x=\text{for all}"## [("x", testEquationTarget)]
#guard equationCheckSucceeds r##"x=\mbox{for all}"## [("x", testEquationTarget)]
#guard equationCheckSucceeds r##"x=\textnormal{for all}"## [("x", testEquationTarget)]
#guard (styledSymbolCommands ++ accentCommands).all fun command =>
  texCommandArgumentArity command ≥ 1
#guard textGroupCommands.all fun command => texCommandArgumentArity command ≥ 1
#guard equationCheckSucceeds r##"x\bm{\times}y"##
  [("x", testEquationTarget), ("y", testEquationTarget)]
#guard equationCheckSucceeds r##"x\mathbf{+}y"##
  [("x", testEquationTarget), ("y", testEquationTarget)]
#guard equationCheckSucceeds r##"x\boldsymbol{\cdot}y"##
  [("x", testEquationTarget), ("y", testEquationTarget)]
#guard equationCheckFailsWith r##"x=\textbf{for \(t>0\)}"##
  [("x", testEquationTarget)] "unbound symbol 't'"
#guard equationCheckSucceeds r##"x=\textbf{for \(t>0\)}"##
  [("x", testEquationTarget), ("t", testEquationTarget)]
#guard equationCheckFailsWith r##"\mathbf{x+\text{for $t>0$}}"##
  [("t", testEquationTarget)] "unbound symbol '\\mathbf{x}'"
#guard equationCheckSucceeds r##"\mathbf{x+\text{for $t>0$}}"##
  [(r##"\mathbf{x}"##, testEquationTarget), ("t", testEquationTarget)]
#guard equationCheckFailsWith r##"x=\text{for $t>0$}"##
  [("x", testEquationTarget)] "unbound symbol 't'"
#guard equationCheckSucceeds r##"x=\text{for $t>0$}"##
  [("x", testEquationTarget), ("t", testEquationTarget)]
#guard ((tokenize r##"\text{when \textbf{$t>0$}}"##).filter
  (fun token => token.value == "t")).size == 1
#guard
  let source := r##"\operatorname*{arg\,min}x"##
  texArgumentEnd source.toList.toArray "\\operatorname*".length ==
    "\\operatorname*{arg\\,min}".length
#guard ["frac", "dfrac", "tfrac"].all fun command =>
  texCommandArgumentArity command == 2
#guard (normalizeTeX r##"\operatorname*{arg   min}"##).text ==
  r##"\operatorname*{arg min}"##
#guard equationCheckSucceeds r##"\operatorname{arg\,min} f"##
  [(r##"\operatorname{arg\,min}"##, testEquationTarget), ("f", testEquationTarget)]
#guard equationCheckSucceeds r##"\operatorname{arg\,min} f"## [("f", testEquationTarget)]
#guard equationCheckSucceeds r##"\operatorname*{argmin} f"##
  [(r##"\operatorname*{argmin}"##, testEquationTarget), ("f", testEquationTarget)]
#guard equationCheckSucceeds r##"\operatorname*{argmin} f"## [("f", testEquationTarget)]
#guard equationCheckSucceeds r##"\mathop{\mathrm{argmin}} f"##
  [(r##"\mathrm{argmin}"##, testEquationTarget), ("f", testEquationTarget)]
#guard equationCheckFailsWith r##"\mathop{f}(x)"## [("x", testEquationTarget)]
  "unbound symbol 'f'"
#guard equationCheckSucceeds r##"\mathop{f}(x)"##
  [("f", testEquationTarget), ("x", testEquationTarget)]
#guard canonicalizeMathAtomKey r##"\mathop{f}"## == "f"
#guard (normalizeTeX r##"\mathop f"##).text == r##"\mathop f"##
#guard (normalizeTeX r##"\mathop {f}"##).text == "f"
#guard (normalizeTeX r##"\mathord{\alpha}i"##).text ==
  (normalizeTeX r##"\alpha i"##).text
#guard
  let tex := r##"\mathord{\alpha}i"##
  let normalized := normalizeTeX tex
  normalized.text == r##"\alpha i"## &&
    normalized.sourceStarts[6]? == some (tex.length - 1) &&
    normalized.sourceStops[6]? == some (tex.length - 1)
#guard (normalizeTeX r##"\alpha\mathord{i}"##).text ==
  (normalizeTeX r##"\alpha i"##).text
#guard
  let tex := r##"\alpha\mathord{i}"##
  let normalized := normalizeTeX tex
  normalized.text == r##"\alpha i"## &&
    normalized.sourceStarts[6]? == some 15 &&
    normalized.sourceStops[6]? == some 15
#guard equationCheckSucceeds r##"x_{\mathord{\alpha}i}"##
  [(r##"x_{\alpha i}"##, testEquationTarget)]
#guard equationCheckSucceeds r##"x_{\mathord{\alpha}i}"##
  [("x", testEquationTarget), (r##"\alpha"##, testEquationTarget), ("i", testEquationTarget)]
#guard equationCheckSucceeds r##"f_1"##
  [(r##"\mathop{f_1}"##, testEquationTarget)]
#guard equationCheckSucceeds r##"\mathop{f_1}"## [("f_1", testEquationTarget)]
#guard canonicalizeMathAtomKey r##"\mathbin{\mathop{f}}"## == "f"
#guard canonicalizeMathAtomKey r##"\mathop{f_1 + g}"## ==
  (normalizeTeX r##"f_1 + g"##).text
#guard canonicalizeMathAtomKey r##"\mathop{\operatorname{\{}}"## ==
  (normalizeTeX r##"\operatorname{\{}"##).text
#guard canonicalizeMathAtomKey r##"\mathop{\}}"## ==
  (normalizeTeX r##"\}"##).text
#guard canonicalizeMathAtomKey r##"\mathop{a\\}"## ==
  (normalizeTeX r##"a\\"##).text
private def hasUnmatchedClosingBrace (key : String) : Bool := Id.run do
  let mut depth := 0
  for char in key.toList do
    if char == '{' then
      depth := depth + 1
    else if char == '}' then
      if depth == 0 then return true
      depth := depth - 1
  return false
#guard mathAtomCommands.all fun command =>
  !hasUnmatchedClosingBrace (canonicalizeMathAtomKey ("\\" ++ command ++ "{f_1}"))
#guard equationCheckSucceeds r##"(\mathop{f}, g)=(1,2)"##
  [("f", .definition "tuple member"), ("g", .definition "tuple member")]
#guard equationCheckSucceeds r##"\mathop{f_i}=1"##
  [("f", .definition "indexed head"), ("i", testEquationTarget)]
#guard equationCheckSucceeds r##"\mathop{f_i}=1"## [("f_i", .definition "indexed head")]
#guard !startsDefinition "f" r##"\mathop{f}+g=1"##
#guard equationCheckSucceeds r##"\mathop{f}_1=1"## [("f", .definition "indexed head")]
#guard equationCheckSucceeds r##"\mathop{f}[1]=1"## [("f", .definition "indexed head")]
#guard equationCheckSucceeds r##"(\mathop{f}_1, g)=(1,2)"##
  [("f", .definition "indexed tuple head"), ("g", .definition "tuple member")]
#guard !startsDefinition "f" r##"\mathop{f}_1+g=1"##
#guard startsDefinition "f_i" r##"\mathop{f}_i=1"##
#guard equationCheckSucceeds r##"\mathop{f}_i=1"##
  [("f_i", .definition "wrapped indexed head")]
#guard equationCheckSucceeds r##"\mathop{f}_i=1"##
  [("f", .definition "wrapped base head"), ("i", testEquationTarget)]
#guard startsDefinition "f_i" r##"(\mathop{f}_i, g)=(1,2)"##
#guard equationCheckSucceeds r##"\mathop{f}_i + x^{f_i}"##
  [("f_i", testEquationTarget), ("x", testEquationTarget)]
#guard
  let tex := r##"\mathop{f}_i"##
  match matchSymbolsE [tex] [{ key := "f_i", target := testEquationTarget }] with
  | .ok [range] => range.start == 0 && range.stop == tex.length
  | _ => false
#guard equationCheckFailsWith r##"\mathop{f g}_i"##
  [("f", testEquationTarget), ("g_i", testEquationTarget)]
  "equation: binding `g_i` partially intersects a math-atom wrapper; move the index inside the wrapper"
#guard equationCheckFailsWith r##"f+\mathop{g+h}"##
  [("f+g", testEquationTarget), ("h", testEquationTarget)]
  "equation: binding `f+g` partially intersects a math-atom wrapper; bind the whole wrapped expression, or don't let a binding cross the `\\mathop{…}` boundary"
#guard
  let tex := r##"\mathop{f}_i + g"##
  match matchSymbolsE [tex]
      [{ key := "f_i", target := testEquationTarget },
       { key := "g", target := testEquationTarget }] with
  | .ok [indexed, trailing] =>
    indexed.start == 0 && indexed.stop ≤ trailing.start && trailing.bindingIndex == 1
  | _ => false
#guard !startsDefinition "f_i" r##"\mathop{f}_i+g=1"##
#guard equationCheckSucceeds r##"\mathop{f}=1"##
  [("f", .definition "operator")]
#guard equationCheckSucceeds r##"\mathop{f}=1"##
  [(r##"\mathop{f}"##, .definition "operator")]
#guard equationCheckSucceeds r##"\mathop{f}(x) + x^{f}"##
  [("f", testEquationTarget), ("x", testEquationTarget)]
#guard equationCheckFailsWith r##"\mathop{\mathrm{argmin}} f"##
  [("f", testEquationTarget)] "unbound symbol"
#guard equationCheckSucceeds r##"\textstyle{x}"## [("x", testEquationTarget)]
#guard equationCheckFailsWith r##"\textstyle{x}"## [] "unbound symbol 'x'"
#guard equationCheckSucceeds r##"\mathop{\mathrm{argmin}} f"##
  [(r##"\mathrm{argmin}"##, testEquationTarget), ("f", testEquationTarget)]
#guard equationCheckFailsWith r##"\operatorname{argmin}"##
  [("a", testEquationTarget)] "binding 'a' matches no symbol"
#guard
  let spaced : ScopeBinding := {
    key := r##"x_{\text{in situ}}"##
    target := .target (.url "text" "in-situ")
  }
  let compact : ScopeBinding := {
    key := r##"x_{\text{insitu}}"##
    target := .target (.url "text" "insitu")
  }
  let visible := addVisibleBinding (addVisibleBinding #[] spaced) compact
  visible.size == 2 &&
    matchedVisibleTarget? visible r##"x_{\text{in situ}}"## true == some spaced.target &&
    matchedVisibleTarget? visible r##"x_{\text{insitu}}"## true == some compact.target
#guard (normalizeTeX r##"x_{\text{in situ}}"##).text !=
  (normalizeTeX r##"x_{\text{insitu}}"##).text
#guard
  let tex := r##"x_{\mathbf {1}}"##
  match matchInlineSymbolsE tex [{ key := r##"x_{\mathbf{1}}"##, target := testEquationTarget }] with
  | .ok [range] => range.start == 0 && range.stop == tex.length
  | _ => false
#guard
  let tex := r##"\mathop{f}"##
  let chars := tex.toList.toArray
  match matchSymbolsE [tex] [{ key := "f", target := testEquationTarget }] with
  | .ok [range] =>
      range.start == 8 && range.stop == 9 && range.stop ≤ chars.size &&
        charsToString chars range.start range.stop == "f"
  | _ => false
#guard equationCheckFailsWith r##"x=\boldsymbol{\alpha}"##
  [("x", testEquationTarget), (r##"\alpha"##, testEquationTarget)] "unbound symbol"

#guard equationCheckSucceeds r##"x=3\,\mathrm{m/s}"## [("x", testEquationTarget)]
#guard equationCheckSucceeds r##"x=3\,\mathrm{m^{-1}}"## [("x", testEquationTarget)]
#guard equationCheckSucceeds r##"x=3\,\mathrm{m\,s^{-1}}"## [("x", testEquationTarget)]
#guard equationCheckSucceeds r##"x=3\,\mathrm{dB/K}"## [("x", testEquationTarget)]
#guard equationCheckSucceeds r##"x=3\,\mathrm{m s^{-1}}"## [("x", testEquationTarget)]
#guard equationCheckSucceeds r##"x=3\,\mathrm{dB\,K^{-1}}"## [("x", testEquationTarget)]
#guard equationCheckSucceeds r##"x=3\,\mathrm{m\;s^{-1}}"## [("x", testEquationTarget)]
#guard equationCheckSucceeds r##"x=3\,\mathrm{m\cdot s^{-1}}"## [("x", testEquationTarget)]
#guard equationCheckFailsWith r##"x=\mathrm{ms x}"## [("x", testEquationTarget)]
  "unbound symbol '\\mathrm{msx}'"
#guard equationCheckSucceeds r##"x=\mathrm{ms x}"##
  [("x", testEquationTarget), (r##"\mathrm{ms x}"##, testEquationTarget)]
#guard equationCheckFailsWith r##"x=\mathrm{m - s}"## [("x", testEquationTarget)]
  "unbound symbol '\\mathrm{m}'"
#guard equationCheckFailsWith r##"x=\mathrm{m-s}"## [("x", testEquationTarget)]
  "unbound symbol '\\mathrm{m}'"
#guard equationCheckFailsWith r##"x=\mathrm{m/foo}"## [("x", testEquationTarget)]
  "unbound symbol '\\mathrm{m}'"
#guard equationCheckSucceeds r##"x=\mathrm{m/foo}"##
  [("x", testEquationTarget), (r##"\mathrm{m/foo}"##, testEquationTarget)]

private def dimensionPrefixExamples :=
  [r##"\hspace{1em} x=1"##, r##"\hspace*{1em} x=1"##,
   r##"\kern1em x=1"##, r##"\kern 1em x=1"##,
   r##"\mkern1mu x=1"##, r##"\hskip1em x=1"##]

#guard dimensionPrefixExamples.all fun tex =>
  equationCheckSucceeds tex [("x", .definition "definition head")]
#guard (normalizeTeX r##"x_{i\hspace{1em} j}"##).text ==
  (normalizeTeX r##"x_{i\hspace{1em}j}"##).text
#guard equationCheckSucceeds r##"x_{i\hspace{1em} j}"##
  [(r##"x_{i\hspace{1em}j}"##, testEquationTarget)]
#guard equationCheckSucceeds r##"x_{i\hspace{1em}j}"##
  [(r##"x_{i\hspace{1em} j}"##, testEquationTarget)]
#guard (normalizeTeX r##"\kern 1em x=1"##).text ==
  (normalizeTeX r##"\kern1em x=1"##).text
#guard equationCheckSucceeds r##"A_\mathfrak{i} = 0"##
  [(r##"A_\mathfrak{i}"##, .definition "fraktur variable")]

#guard equationCheckSucceeds "0.\\overline{3}=1" []
#guard equationCheckSucceeds r##"\forall x_{1} \in S"##
  [(r##"x_{1}"##, .bound "universal subscript"), ("S", testEquationTarget)]

private def binderStopsAtRelation (relation : String) : Bool := Id.run do
  let chars := ("i" ++ relation ++ " S").toList.toArray
  return binderSegmentEnd chars 0 chars.size == 1

#guard ["\\notin", "\\ni", "\\subset", "\\subseteq", "\\supset", "\\supseteq",
  "\\ne", "\\neq", "\\leqslant", "\\geqslant"].all binderStopsAtRelation

private def stopsAtQuantifierSeparator (separator : String) : Bool := Id.run do
  let chars := ("i" ++ separator ++ " P").toList.toArray
  return quantifierBinderEnd chars 0 0 chars.size == 1

#guard [",", ":", "\\colon", ".", "\\mid"].all
  stopsAtQuantifierSeparator

private def continuesPastQuantifierSpacing (spacing : String) : Bool := Id.run do
  let source := "i" ++ spacing ++ " P"
  let chars := source.toList.toArray
  return quantifierBinderEnd chars 0 0 chars.size == chars.size

#guard ["\\;", "\\quad", "\\,", "\\ "].all continuesPastQuantifierSpacing

private def stopsAtEnclosingQuantifierGroupClose (source : String) : Bool := Id.run do
  let chars := source.toList.toArray
  let quantifierStart := 1
  let start := skipSharedSpacing chars (quantifierStart + "\\forall".length) chars.size
  return quantifierBinderEnd chars quantifierStart start chars.size == start + 1

#guard [r##"(\forall x) P"##, r##"[\forall x] P"##, r##"{\forall x} P"##].all
  stopsAtEnclosingQuantifierGroupClose

#guard equationCheckSucceeds r##"(\forall x\, P(x)), (\forall y\, Q(y))"##
  [("x", .bound "first quantifier"), ("P", testEquationTarget),
   ("y", .bound "second quantifier"), ("Q", testEquationTarget)]
#guard equationCheckFailsWith r##"(\forall x\, P(x)), (\forall y\, Q(y))"##
  [("x", .bound "first quantifier"), ("P", .bound "not a binder"),
   ("y", .bound "second quantifier"), ("Q", testEquationTarget)]
  "is bound but no"
#guard equationCheckFailsWith r##"(\forall x\, P(x)), (\forall y\, Q(y))"##
  [("x", .bound "first quantifier"), ("P", testEquationTarget),
   ("y", .bound "second quantifier"), ("Q", .bound "not a binder")]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall 0 \le x\,\le 3: P(x)"##
  [("x", .bound "quantified index"), ("P", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall 0 \le x\,\le 3: P(x)"##
  [("x", testEquationTarget), ("P", .bound "not a binder")]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall x \in A \quad 0 < y"##
  [("x", .bound "quantified variable"), ("A", testEquationTarget), ("y", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall x \in A \quad 0 < y"##
  [("x", testEquationTarget), ("A", .bound "not a binder"), ("y", testEquationTarget)]
  "is bound but no"
#guard equationCheckFailsWith r##"\forall x \in A \quad 0 < y"##
  [("x", testEquationTarget), ("A", testEquationTarget), ("y", .bound "not a binder")]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall a \le x \le b: P(x)"##
  [("a", testEquationTarget), ("x", .bound "quantified index"),
   ("b", testEquationTarget), ("P", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall a \le x \le b: P(x)"##
  [("a", .bound "not a binder"), ("x", testEquationTarget),
   ("b", testEquationTarget), ("P", testEquationTarget)]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall a \le x \quad \le b: P(x)"##
  [("x", .bound "middle variable"), ("a", testEquationTarget),
   ("b", testEquationTarget), ("P", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall a \le x \quad \le b: P(x)"##
  [("x", testEquationTarget), ("a", .bound "not a binder"),
   ("b", testEquationTarget), ("P", testEquationTarget)]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall x_\alpha {P}(x_\alpha)"##
  [(r##"x_\alpha"##, .bound "subscripted variable"), ("P", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall x_\alpha {P}(x_\alpha)"##
  [(r##"x_\alpha"##, .bound "subscripted variable"), ("P", .bound "not a binder")]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall x_\mathrm{a}, P(x_\mathrm{a})"##
  [(r##"x_\mathrm{a}"##, .bound "styled subscript"), ("P", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall x_\mathrm{a}, P(x_\mathrm{a})"##
  [(r##"x_\mathrm{a}"##, .bound "styled subscript"), ("P", .bound "not a binder")]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall x', P(x')"##
  [("x'", .bound "primed variable"), ("P", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall x', P(x')"##
  [("x'", .bound "primed variable"), ("P", .bound "not a binder")]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall x'', P(x'')"##
  [("x''", .bound "double-primed variable"), ("P", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall x'', P(x'')"##
  [("x''", .bound "double-primed variable"), ("P", .bound "not a binder")]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall x^\prime, P(x^\prime)"##
  [("x^\\prime", .bound "prime-command variable"), ("P", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall x^\prime, P(x^\prime)"##
  [("x^\\prime", .bound "prime-command variable"), ("P", .bound "not a binder")]
  "is bound but no"
#guard fullEquationKeyExtentMismatchDetected r##"\forall x'"## "x'" 8 9
#guard fullEquationKeyExtentMismatchDetected r##"\forall x_1"## "x_1" 8 9
#guard equationCheckSucceeds r##"\forall\, 0 \le i \le 3:\ L[i,i]"##
  [("i", .bound "quantified index"), ("L", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall\, 0 \le i \le 3:\ L[i,i]"##
  [("i", testEquationTarget), ("L", .bound "not a binder")]
  "is bound but no"
#guard equationCheckSucceeds r##"(\forall x_1): P(x_1)"##
  [("x_1", .bound "quantified subscript"), ("P", testEquationTarget)]
#guard equationCheckSucceeds r##"\forall {x _ i}, P(x_i)"##
  [("x_i", .bound "grouped quantified subscript"), ("P", testEquationTarget)]
#guard equationCheckSucceeds r##"\forall x_1.2y=0"##
  [("x_1", .bound "quantified subscript"), ("y", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall x_1.2y=0"##
  [("x_1", testEquationTarget), ("y", .bound "not a binder")]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall x\quad P(x)=0"##
  [("x", .bound "quantified variable"), ("P", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall x\quad P(x)=0"##
  [("x", testEquationTarget), ("P", .bound "not a binder")]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall x\, P(x)"##
  [("x", .bound "quantified variable"), ("P", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall x\, P(x)"##
  [("x", testEquationTarget), ("P", .bound "not a binder")]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall i,\, f(i)=0"##
  [("i", .bound "quantified variable"), ("f", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall i,\, f(i)=0"##
  [("i", testEquationTarget), ("f", .bound "not a binder")]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall i \le n: P(i)"##
  [("i", .bound "quantified variable"), ("n", testEquationTarget), ("P", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall i \le n: P(i)"##
  [("i", testEquationTarget), ("n", .bound "not a binder"), ("P", testEquationTarget)]
  "is bound but no"
#guard equationCheckSucceeds r##"\forall 0.5 \le x \le 3: P(x)"##
  [("x", .bound "quantified index"), ("P", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall 0.5 \le x \le 3: P(x)"##
  [("x", .bound "quantified index"), ("P", .bound "not a binder")]
  "is bound but no"
#guard
  let source := r##"f(i,j)"##
  let chars := source.toList.toArray
  quantifierBinderEnd chars 0 0 chars.size == chars.size

#guard equationCheckFailsWith "\\bigcup_{i\\notin S} x"
  [("i", testEquationTarget), ("S", .bound "not a binder"), ("x", testEquationTarget)]
  "is bound but no"
#guard equationCheckSucceeds "\\bigcup_{i\\notin S} x"
  [("i", .bound "big union index"), ("S", testEquationTarget), ("x", testEquationTarget)]

private def sumBoundTex (limits : String) := "\\sum_{" ++ limits ++ "} i"

private def binderRangeTokens (limits : String) : Array String := Id.run do
  let chars := limits.toList.toArray
  let some (start, stop) := binderSegmentRange chars 0 chars.size | return #[]
  return (tokenize (charsToString chars start stop)).map (·.value)

#guard binderRangeTokens r##"0\: \le i \le 3"## == #["i"]
#guard binderRangeTokens r##"0\,\le\, i\,\le\,3"## == #["i"]

#guard equationCheckFailsWith (sumBoundTex "i\\le n")
  [("i", .bound "sum index"), ("n", .bound "free upper limit")] "is bound but no"
#guard equationCheckSucceeds (sumBoundTex "i\\le n")
  [("i", .bound "sum index"), ("n", testEquationTarget)]
#guard equationCheckFailsWith (sumBoundTex "i<n")
  [("i", .bound "sum index"), ("n", .bound "free upper limit")] "is bound but no"
#guard equationCheckSucceeds (sumBoundTex "i<n")
  [("i", .bound "sum index"), ("n", testEquationTarget)]
#guard equationCheckFailsWith (sumBoundTex "i=1}^{n")
  [("i", .bound "sum index"), ("n", .bound "free upper limit")] "is bound but no"
#guard equationCheckSucceeds (sumBoundTex "i=1}^{n")
  [("i", .bound "sum index"), ("n", testEquationTarget)]

#guard equationCheckSucceeds r##"\min_{0 \le i \le 3} L[i,i]"##
  [("i", .bound "minimum index"), ("L", testEquationTarget)]
#guard equationCheckFailsWith r##"\min_{0 \le i \le n}"##
  [("i", testEquationTarget), ("n", .bound "free upper limit")] "is bound but no"
#guard equationCheckSucceeds r##"\sum_{1 \le k \le K} k"##
  [("k", .bound "sum index"), ("K", testEquationTarget)]
#guard equationCheckSucceeds r##"\forall\, 0 \le i \le 3:\ L[i,i]"##
  [("i", .bound "universal index"), ("L", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall i,\, f(i)=0"##
  [("i", .bound "universal index"), ("f", .bound "not a binder")] "is bound but no"
#guard equationCheckSucceeds r##"\forall i,\, f(i)=0"##
  [("i", .bound "universal index"), ("f", testEquationTarget)]
#guard equationCheckSucceeds r##"\exists i,\, f(i)=0"##
  [("i", .bound "existential index"), ("f", testEquationTarget)]
#guard equationCheckFailsWith r##"\forall\, 0 \le i \le 3:\ L[i,i]"##
  [("i", .bound "universal index"), ("L", .bound "predicate symbol")] "is bound but no"
#guard equationCheckSucceeds r##"\min_{0\: \le i \le 3} L[i,i]"##
  [("i", .bound "minimum index"), ("L", testEquationTarget)]
#guard equationCheckFailsWith r##"\min_{0\: \le i \le 3} L[i,i]"##
  [("i", .bound "minimum index"), ("3", .bound "free upper limit"),
   ("L", testEquationTarget)] "binding key '3' contains no identifier"
#guard equationCheckSucceeds r##"\min_{0\,\le\, i\,\le\,3} L[i,i]"##
  [("i", .bound "minimum index"), ("L", testEquationTarget)]
#guard equationCheckFailsWith r##"\min_{0\,\le\, i\,\le\,3} L[i,i]"##
  [("i", .bound "minimum index"), ("3", .bound "free upper limit"),
   ("L", testEquationTarget)] "binding key '3' contains no identifier"

private def otherBinderOperators :=
  ["\\prod", "\\min", "\\max", "\\operatorname{arg\\,min}",
    "\\operatorname*{arg\\,min}", "\\operatorname{arg\\,max}",
    "\\operatorname*{arg\\,max}", "\\argmin", "\\argmax", "\\bigcup"]

#guard otherBinderOperators.all fun operator =>
  equationCheckFailsWith (operator ++ "_{i\\le n} i")
    [("i", .bound "operator index"), ("n", .bound "free upper limit")] "is bound but no"

#guard equationCheckSucceeds r##"\operatorname{arg\,min}_x f"##
  [("x", .bound "operator index"), ("f", testEquationTarget)]
#guard equationCheckSucceeds r##"\operatorname*{argmin}_x f"##
  [("x", .bound "operator index"), ("f", testEquationTarget)]
#guard equationCheckSucceeds r##"\mathop{\mathrm{argmin}}_x f"##
  [(r##"\mathrm{argmin}"##, testEquationTarget), ("x", .bound "operator index"),
    ("f", testEquationTarget)]

private def decoratedSetBuilder := r##"A=\{x_i \in S : x_i > 0\}"##

#guard equationCheckSucceeds decoratedSetBuilder
  [("A", .definition "set"),
   ("x_i", .bound "set-builder variable"),
   ("S", testEquationTarget)]

#guard equationCheckFailsWith decoratedSetBuilder
  [("A", .definition "set"),
   ("x_i", .bound "set-builder variable"),
   ("S", .bound "set")]
  "is bound but no"

#guard equationCheckFailsWith decoratedSetBuilder
  [("A", .definition "set"),
   ("x", testEquationTarget),
   ("i", .bound "subscript"),
   ("S", testEquationTarget)]
  "is bound but no"

private def filteredSetBuilder := r##"A=\{j \in \{1,2,3\}, j<h\}"##

#guard equationCheckFailsWith filteredSetBuilder
  [("A", .definition "set"),
   ("j", .bound "set-builder variable"),
   ("h", .bound "filter variable")]
  "is bound but no"

#guard equationCheckSucceeds filteredSetBuilder
  [("A", .definition "set"),
   ("j", .bound "set-builder variable"),
   ("h", testEquationTarget)]

private def tupleSetBuilder := r##"A=\{(x,y) \in S : x<y\}"##

#guard equationCheckSucceeds tupleSetBuilder
  [("A", .definition "set"),
   ("x", .bound "tuple variable"),
   ("y", .bound "tuple variable"),
   ("S", testEquationTarget)]

#guard equationCheckFailsWith r##"A=\{x,y\}"##
  [("A", .definition "set"),
   ("x", .bound "set literal variable"),
   ("y", testEquationTarget)]
  "is bound but no"

end LinkedEquationEndToEndChecks

section LinkedEquationDefinitionChecks

private def alignedDefinitionTex := r##"\begin{aligned}
a &= 1 \\
x'_{\min} &= 0
\end{aligned}"##

#guard (startsDefinition r##"x'_{\min}"## alignedDefinitionTex)
#guard (startsDefinition "x" r##"\begin{array}{ll}x & = 1\end{array}"##)
#guard (startsDefinition "x" r##"\begin{aligned}a &= 1 \\ x &= 2\end{aligned}"##)
#guard (startsDefinition "x" "& x=1")
#guard (startsDefinition "x" r##"&\quad x=1"##)
#guard !(startsDefinition "x" r##"&\quad 2x=1"##)
#guard ["\\quad", "\\qquad", "\\,", "\\;", "\\:", "\\!", "\\ ", "~", "\\hspace{1em}"].all
  fun spacing => startsDefinition "x" ("&" ++ spacing ++ " x=1")
#guard !(startsDefinition "x" "2x=1")
#guard !(startsDefinition "x" r##"\begin{aligned}\substack{a \\ x &= 2} &= 1\end{aligned}"##)
#guard equationCheckFailsWith "2x=1" [("x", .definition "embedded symbol")]
  "is def but is not a symbol"

#guard equationCheckSucceeds "x[t] = y"
  [("x", .definition "indexed value"), ("t", .index "array index"), ("y", testEquationTarget)]
#guard equationCheckFailsWith "x[t] = y"
  [("x", .definition "indexed value"), ("t", .bound "array index"), ("y", testEquationTarget)]
  "is bound but no"
#guard equationCheckSucceeds "x_{t} = y"
  [("x", .definition "indexed value"), ("t", .index "subscript index"), ("y", testEquationTarget)]
#guard equationCheckFailsWith "x_{t} = y"
  [("x", .definition "indexed value"), ("t", .bound "subscript index"), ("y", testEquationTarget)]
  "is bound but no"
#guard equationCheckSucceeds "(a,b) = c"
  [("a", .definition "first tuple value"), ("b", .definition "second tuple value"),
   ("c", testEquationTarget)]

end LinkedEquationDefinitionChecks

section LinkedEquationSetBuilderChecks

#guard binderVariableRanges r##"\{x : P(x)\}"## == #[(2, 3)]
#guard binderVariableRanges r##"\{x \mid P(x)\}"## == #[(2, 3)]
#guard binderVariableRanges r##"\{x | P(x)\}"## == #[(2, 3)]
#guard binderVariableRanges r##"\{x \in S \mid P(x)\}"## == #[(2, 3)]
#guard binderVariableRanges r##"\{x \in S : P(x)\}"## == #[(2, 3)]
#guard binderVariableRanges r##"\{x_i \in S : P\}"## == #[(2, 5)]
#guard occursInBinder r##"\{x_i \in S : P\}"## ⟨0, 2, 3, 0⟩
#guard occursInBinder r##"\{x_i \in S : P\}"## ⟨0, 2, 5, 0⟩
#guard !(occursInBinder r##"\{x_i \in S : P\}"## ⟨0, 4, 5, 0⟩)
#guard !(occursInBinder r##"\{x_i \in S : P\}"## ⟨0, 10, 11, 0⟩)
#guard binderVariableRanges r##"\{x_{ij} \in S\}"## == #[(2, 8)]
#guard occursInBinder r##"\{x_{ij} \in S\}"## ⟨0, 2, 3, 0⟩
#guard occursInBinder r##"\{x_{ij} \in S\}"## ⟨0, 2, 8, 0⟩
#guard !(occursInBinder r##"\{x_{ij} \in S\}"## ⟨0, 5, 6, 0⟩)
#guard !(occursInBinder r##"\{x_{ij} \in S\}"## ⟨0, 6, 7, 0⟩)
#guard !(occursInBinder r##"\{x_{ij} \in S\}"## ⟨0, 13, 14, 0⟩)
#guard binderVariableRanges r##"\{x' \in S\}"## == #[(2, 4)]
#guard occursInBinder r##"\{x' \in S\}"## ⟨0, 2, 3, 0⟩
#guard occursInBinder r##"\{x' \in S\}"## ⟨0, 2, 4, 0⟩
#guard !(occursInBinder r##"\{x' \in S\}"## ⟨0, 9, 10, 0⟩)
#guard binderVariableRanges r##"\{(x_1, y_1) \in S : P\}"## == #[(3, 6), (8, 11)]
#guard occursInBinder r##"\{(x_1, y_1) \in S : P\}"## ⟨0, 3, 4, 0⟩
#guard occursInBinder r##"\{(x_1, y_1) \in S : P\}"## ⟨0, 3, 6, 0⟩
#guard occursInBinder r##"\{(x_1, y_1) \in S : P\}"## ⟨0, 8, 11, 0⟩
#guard !(occursInBinder r##"\{(x_1, y_1) \in S : P\}"## ⟨0, 5, 6, 0⟩)
#guard !(occursInBinder r##"\{(x_1, y_1) \in S : P\}"## ⟨0, 10, 11, 0⟩)
#guard !(occursInBinder r##"\{(x_1, y_1) \in S : P\}"## ⟨0, 17, 18, 0⟩)
#guard binderVariableRanges r##"\{x\,\in S \mid P\}"## == #[(2, 3)]
#guard occursInBinder r##"\{x\,\in S \mid P\}"## ⟨0, 2, 3, 0⟩
#guard !(occursInBinder r##"\{x\,\in S \mid P\}"## ⟨0, 9, 10, 0⟩)
#guard binderVariableRanges r##"\{x\: \in S\}"## == #[(2, 3)]
#guard occursInBinder r##"\{x\: \in S\}"## ⟨0, 2, 3, 0⟩
#guard !(occursInBinder r##"\{x\: \in S\}"## ⟨0, 10, 11, 0⟩)
#guard binderVariableRanges r##"\{x \in A, y \in B \mid P\}"## == #[(2, 3), (11, 12)]
#guard occursInBinder r##"\{x \in A, y \in B \mid P\}"## ⟨0, 2, 3, 0⟩
#guard occursInBinder r##"\{x \in A, y \in B \mid P\}"## ⟨0, 11, 12, 0⟩
#guard !(occursInBinder r##"\{x \in A, y \in B \mid P\}"## ⟨0, 8, 9, 0⟩)
#guard !(occursInBinder r##"\{x \in A, y \in B \mid P\}"## ⟨0, 17, 18, 0⟩)
#guard binderVariableRanges r##"\{(x,y) \in S : P\}"## == #[(3, 4), (5, 6)]
#guard occursInBinder r##"\{(x,y) \in S : P\}"## ⟨0, 3, 4, 0⟩
#guard occursInBinder r##"\{(x,y) \in S : P\}"## ⟨0, 5, 6, 0⟩
#guard !(occursInBinder r##"\{(x,y) \in S : P\}"## ⟨0, 12, 13, 0⟩)
#guard binderVariableRanges r##"\{j \in \{1,2,3\}, j<h\}"## == #[(2, 3)]
#guard occursInBinder r##"\{j \in \{1,2,3\}, j<h\}"## ⟨0, 2, 3, 0⟩
#guard !(occursInBinder r##"\{j \in \{1,2,3\}, j<h\}"## ⟨0, 19, 20, 0⟩)
#guard !(occursInBinder r##"\{j \in \{1,2,3\}, j<h\}"## ⟨0, 21, 22, 0⟩)
#guard binderVariableRanges r##"\{x_i \in S, x_i < h\}"## == #[(2, 5)]
#guard occursInBinder r##"\{x_i \in S, x_i < h\}"## ⟨0, 2, 3, 0⟩
#guard occursInBinder r##"\{x_i \in S, x_i < h\}"## ⟨0, 2, 5, 0⟩
#guard !(occursInBinder r##"\{x_i \in S, x_i < h\}"## ⟨0, 4, 5, 0⟩)
#guard !(occursInBinder r##"\{x_i \in S, x_i < h\}"## ⟨0, 13, 16, 0⟩)
#guard !(occursInBinder r##"\{x_i \in S, x_i < h\}"## ⟨0, 19, 20, 0⟩)
#guard occursInBinder r##"\{x \in S \mid P(x)\}"## ⟨0, 2, 3, 0⟩
#guard !(occursInBinder r##"\{x \in S \mid P(x)\}"## ⟨0, 8, 9, 0⟩)
#guard occursInBinder r##"\{x \in S : P(x)\}"## ⟨0, 2, 3, 0⟩
#guard !(occursInBinder r##"\{x \in S : P(x)\}"## ⟨0, 8, 9, 0⟩)
#guard binderVariableRanges r##"\{\{x : P(x)\}\}"## == #[(4, 5)]
#guard occursInBinder r##"\{\{x : P(x)\}\}"## ⟨0, 4, 5, 0⟩
#guard binderVariableRanges r##"\{x,y\}"## == #[]
#guard binderVariableRanges r##"\{0,1\}"## == #[]
#guard binderVariableRanges r##"\{\{0,1\}\}"## == #[]
#guard binderVariableRanges r##"\{x \in S\}"## == #[(2, 3)]

end LinkedEquationSetBuilderChecks

private def matchRangesAreSortedAndDisjoint (lineLength : Nat)
    (lineMatches : Array EquationMatch) : Bool := Id.run do
  let mut previousStart? : Option Nat := none
  let mut previousStop := 0
  for matchInfo in lineMatches do
    if matchInfo.start > matchInfo.stop || matchInfo.stop > lineLength then
      return false
    if let some previousStart := previousStart? then
      if matchInfo.start < previousStart || matchInfo.start < previousStop then
        return false
    previousStart? := some matchInfo.start
    previousStop := matchInfo.stop
  return true

private def fallbackMathHtml (line : String) (lineMatches : Array EquationMatch)
    (hrefs : Array String) : Html := Id.run do
  let chars := line.toList.toArray
  unless matchRangesAreSortedAndDisjoint chars.size lineMatches do
    return .text line
  if lineMatches.isEmpty then
    return .text line
  let mut cursor := 0
  let mut children := #[]
  for matchInfo in lineMatches do
    if cursor < matchInfo.start then
      children := children.push <| .text (charsToString chars cursor matchInfo.start)
    let symbol := charsToString chars matchInfo.start matchInfo.stop
    children := children.push <| .element "a"
      #[("class", "smm-eq-fallback"), ("href", hrefs[matchInfo.bindingIndex]!)]
      (.text symbol)
    cursor := matchInfo.stop
  if cursor < chars.size then
    children := children.push <| .text (charsToString chars cursor chars.size)
  return .seq children

private def wrapMatches (line : String) (lineMatches : Array EquationMatch)
    (wrap : EquationMatch → String → String) : Except String String := do
  let chars := line.toList.toArray
  unless matchRangesAreSortedAndDisjoint chars.size lineMatches do
    throw "equation: internal error: symbol match ranges are not sorted and disjoint"
  let mut cursor := 0
  let mut output := ""
  for matchInfo in lineMatches do
    output := output ++ charsToString chars cursor matchInfo.start
    let symbol := charsToString chars matchInfo.start matchInfo.stop
    let modifierStart := skipTeXWhitespace chars matchInfo.stop chars.size
    let hasOptionalOperator := (tokenize symbol).any (·.optional)
    let limited? :=
      if startsAt chars modifierStart "\\limits" &&
          !(modifierStart + 7 < chars.size && isAsciiLetter chars[modifierStart + 7]!) then
        some ("\\limits", modifierStart + 7)
      else if startsAt chars modifierStart "\\nolimits" &&
          !(modifierStart + 9 < chars.size && isAsciiLetter chars[modifierStart + 9]!) then
        some ("\\nolimits", modifierStart + 9)
      else
        none
    if hasOptionalOperator then
      match limited? with
      | some (modifier, modifierStop) =>
        output := output ++ "\\mathop{" ++ wrap matchInfo symbol ++ "}" ++ modifier
        cursor := modifierStop
      | none =>
        output := output ++ wrap matchInfo symbol
        cursor := matchInfo.stop
    else
      output := output ++ wrap matchInfo symbol
      cursor := matchInfo.stop
  output := output ++ charsToString chars cursor chars.size
  return output

private def wrapInlineForTest (source : String) (bindings : List EquationBinding) :
    Option String := do
  let foundRanges ← (matchInlineSymbolsE source bindings).toOption
  (wrapMatches source foundRanges.toArray fun matchInfo symbol =>
    "{\\href{#smm-eq-inline-" ++ toString matchInfo.bindingIndex ++ "}{" ++ symbol ++ "}}").toOption

#guard
  match wrapMatches "abcd" #[⟨0, 0, 3, 0⟩, ⟨0, 2, 4, 1⟩] fun _ symbol => symbol with
  | .error error =>
    error == "equation: internal error: symbol match ranges are not sorted and disjoint"
  | .ok _ => false

#guard wrapInlineForTest r##"\operatorname{arg\,min}\limits_{x} f"## [
    { key := r##"\operatorname{arg\,min}"##, target := testEquationTarget },
    { key := "x", target := testEquationTarget },
    { key := "f", target := testEquationTarget }] ==
  some r##"\mathop{{\href{#smm-eq-inline-0}{\operatorname{arg\,min}}}}\limits_{{\href{#smm-eq-inline-1}{x}}} {\href{#smm-eq-inline-2}{f}}"##
#guard wrapInlineForTest r##"\operatorname{arg\,min}\nolimits_{x}"## [
    { key := r##"\operatorname{arg\,min}"##, target := testEquationTarget },
    { key := "x", target := testEquationTarget }] ==
  some r##"\mathop{{\href{#smm-eq-inline-0}{\operatorname{arg\,min}}}}\nolimits_{{\href{#smm-eq-inline-1}{x}}}"##
#guard wrapInlineForTest r##"\operatorname{arg\,min}\limits"## [] ==
  some r##"\operatorname{arg\,min}\limits"##

private def parseEquation (resolver : Resolver) (contents : Array VersoBlock) :
    DocElabM EquationData := do
  let #[texBlock, bindingBlock] := contents.filter nonempty
    | throwError "equation: expected two code blocks: TeX lines and symbol bindings"
  let tex ← codeBlockText texBlock "TeX lines"
  let equationKey ← currentEquationKey texBlock
  let sectionTag? ← currentSectionTag?
  let bindingsText ← codeBlockText bindingBlock "symbol bindings"
  let lines := (splitEquationLines tex).toList
  if lines.isEmpty then throwError "equation: TeX block has no display lines"
  if Informal.MathLint.enabled (← getOptions) then
    for line in lines do
      if let some failure ← Informal.MathLint.lint? { mode := .display, source := line } then
        throwError "equation: the TeX does not render under KaTeX: {failure.reason}\n{line}"
  let mut bindings := []
  for rawLine in bindingsText.splitOn "\n" do
    let line := rawLine.trimAscii.copy
    if !line.isEmpty then
      let binding ← parseBinding resolver line
      if bindings.any fun existing =>
          (normalizeTeX existing.key).text == (normalizeTeX binding.key).text then
        throwError s!"equation: duplicate binding key '{binding.key}'"
      bindings := bindings ++ [binding]
  if bindings.isEmpty then throwError "equation: binding block has no bindings"
  let ranges ← match checkEquationBindings lines bindings with
    | .ok ranges => pure ranges
    | .error error => throwError s!"{error}"
  if Informal.MathLint.enabled (← getOptions) then
    for lineIndex in [:lines.length] do
      let line := lines[lineIndex]!
      let lineMatches := ranges.toArray.filter (·.lineIndex == lineIndex)
      let wrappedLine ← match wrapMatches line lineMatches fun _ symbol => "{" ++ symbol ++ "}" with
        | .ok wrappedLine => pure wrappedLine
        | .error error => throwError error
      if let some failure ← Informal.MathLint.lint?
          { mode := .display, source := wrappedLine } then
        let mut culprit : Option (String × String) := none
        let mut ambiguous := false
        for matchInfo in lineMatches do
          let candidateLine ← match wrapMatches line #[matchInfo] fun _ symbol =>
              "{" ++ symbol ++ "}" with
            | .ok candidateLine => pure candidateLine
            | .error error => throwError error
          if let some candidateFailure ← Informal.MathLint.lint?
              { mode := .display, source := candidateLine } then
            let key := bindings[matchInfo.bindingIndex]!.key
            if culprit.isSome then
              ambiguous := true
            else
              culprit := some (key, candidateFailure.reason)
        if ambiguous then
          throwError s!"equation: line {lineIndex + 1} has a binding that splits a TeX construct: {failure.reason}\n{wrappedLine}"
        else
          match culprit with
          | some (key, reason) =>
            throwError s!"equation: binding '{key}' splits a TeX construct: {reason}\n{wrappedLine}"
          | none =>
            throwError s!"equation: line {lineIndex + 1} has a binding that splits a TeX construct: {failure.reason}\n{wrappedLine}"
  return { equationKey, sectionTag?, lines, bindings, ranges }

def symbolsDirective (resolver : Resolver) : DirectiveExpanderOf Unit
  | _, contents => do
    let #[bindingBlock] := contents.filter nonempty
      | throwError "symbols: expected one code block of bindings"
    let bindingsText ← codeBlockText bindingBlock "symbol bindings"
    let mut bindings := []
    for rawLine in bindingsText.splitOn "\n" do
      let line := rawLine.trimAscii.copy
      if !line.isEmpty then
        let binding ← parseBinding resolver line
        match keyPatternE binding.key with
        | .ok _ => pure ()
        | .error message => throwError message
        if bindings.any fun existing =>
            (normalizeTeX existing.key).text == (normalizeTeX binding.key).text then
          throwError s!"symbols: duplicate binding key '{binding.key}'"
        if bindingHasSectionRef binding.target then
          throwError s!"symbols: '{binding.key}' links a section with prose; link the declaration, or use eq <tag>"
        match binding.target with
        | .bound .. =>
          throwError s!"symbols: '{binding.key}' is bound; a local kind needs an equation that introduces it"
        | .index .. =>
          throwError s!"symbols: '{binding.key}' is index; a local kind needs an equation that introduces it"
        | .definition .. =>
          throwError s!"symbols: '{binding.key}' is def; a local kind needs an equation that introduces it"
        | _ => pure ()
        bindings := bindings ++ [binding]
    if bindings.isEmpty then throwError "symbols: binding block has no bindings"
    registerBindings <| bindings.map fun binding =>
      { key := binding.key, target := binding.target }
    `(Verso.Doc.Block.concat #[])

private def rewriteLine (line : String) (lineMatches : Array EquationMatch)
    (equationId : String) : Except String String :=
  wrapMatches line lineMatches fun matchInfo symbol =>
    let placeholder := s!"#smm-eq-{equationId}-{matchInfo.bindingIndex}"
    "{\\href{" ++ placeholder ++ "}{" ++ symbol ++ "}}"

private def linkedEquationJs : String := r##"
(function () {
  function render() {
    if (!window.katex) return;
    document.querySelectorAll(".smm-eq-line, .smm-eq-symbol, .smm-m").forEach(function (el) {
      if (el.dataset.rendered === "true") return;
      var tex = el.dataset.tex || el.textContent;
      var targets = Array.from(el.querySelectorAll(".smm-eq-target"));
      window.katex.render(tex, el, {
        displayMode: el.classList.contains("smm-eq-line"),
        throwOnError: false,
        trust: function (ctx) {
          return ctx.command === "\\href" && !/^[a-z]+:/i.test(ctx.url);
        }
      });
      targets.forEach(function (target) { el.appendChild(target); });
      el.dataset.rendered = "true";
    });
    document.querySelectorAll(".smm-eq, .smm-m").forEach(function (equation) {
      equation.querySelectorAll('a[href^="#smm-eq-"]').forEach(function (link) {
        var match = /^#smm-eq-(.*)-(\d+)$/.exec(link.getAttribute("href") || "");
        if (!match) return;
        var target = Array.from(equation.querySelectorAll(".smm-eq-target")).find(function (item) {
          return item.dataset.eq === match[1] && item.dataset.k === match[2];
        });
        if (target) link.href = target.href;
      });
    });
  }
  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", render);
  } else {
    render();
  }
})();
"##

private def linkedEquationCss : String :=
  ".smm-eq { display: block; max-width: 100%; overflow-x: auto; overflow-y: hidden; }\n" ++
  ".smm-eq-line { display: block; width: max-content; }\n" ++
  ".smm-m { white-space: nowrap; }"

def equationBindingDomain : Name := `LinkedEquations.equationBinding

def equationSectionBindingDomain : Name :=
  `LinkedEquations.equationSectionBinding

private def equationSectionBindingKey (sectionTag key : String) : String :=
  s!"{sectionTag}/{(normalizeTeX key).text}"

private def noEquationForKey (sectionTag key : String) : String :=
  s!"eq: no equation in section '{sectionTag}' binds '{key}'"

private def inlineOneOfError (key : String) : String :=
  s!"inline: '{key}' has several targets here; bind the one this sentence means"

private def equationSectionBindingDataFrom? (sectionTag key : String)
    (data? : Option Json) : Except String EquationSectionBindingData := do
  let some data := data? | throw <| noEquationForKey sectionTag key
  fromJson? data

private def getEquationSectionBindingData (state : TraverseState)
    (sectionTag key : String) : Except String EquationSectionBindingData := do
  let domainKey := equationSectionBindingKey sectionTag key
  match state.resolveDomainObject equationSectionBindingDomain domainKey with
  | .error _ => throw <| noEquationForKey sectionTag key
  | .ok _ => pure ()
  let object? := state.getDomainObject? equationSectionBindingDomain domainKey
  equationSectionBindingDataFrom? sectionTag key (object?.map (·.data))

#guard
  match getEquationSectionBindingData
      (TraverseState.initialize ({} : HtmlAssets)) "missing-section" "x" with
  | .error error => error == noEquationForKey "missing-section" "x"
  | .ok _ => false

#guard
  let sectionTag := "accent-reference"
  let data : EquationSectionBindingData := {
    equationKey := "accent-equation"
    bindingIndex := 0
    target := .definition "accented symbol"
  }
  let domainKey := equationSectionBindingKey sectionTag r##"\hat{x}"##
  let action : StateM TraverseState Tag :=
    Verso.Genre.Manual.externalTag (default : InternalId) default "accent-equation"
  let (_, state) := action.run (TraverseState.initialize ({} : HtmlAssets))
  let state := state.saveDomainObject equationSectionBindingDomain domainKey (default : InternalId)
    |>.saveDomainObjectData equationSectionBindingDomain domainKey (toJson data)
  match getEquationSectionBindingData state sectionTag r##"\hat x"## with
  | .ok found =>
    found.equationKey == data.equationKey && found.bindingIndex == data.bindingIndex
  | .error _ => false

private partial def resolveTargetHref (state : TraverseState) (target : Target) :
    Except String String := do
  match target with
  | .domain domain key _ =>
    return (← state.resolveDomainObject domain key).relativeLink
  | .url href _ => pure href
  | .equation sectionTag key _ =>
    let data ← getEquationSectionBindingData state sectionTag key
    match data.target with
    | .bound _ | .index _ | .definition _ =>
      let link ← state.resolveDomainObject equationBindingDomain
        s!"{data.equationKey}:{data.bindingIndex}"
      pure s!"{link.relativeLink}-{data.bindingIndex}"
    | .target target => resolveTargetHref state target
    | .oneOf targets =>
      match targets.head? with
      | some target => resolveTargetHref state target
      | none => throw "equation: oneOf has no resolved alternatives"

private partial def resolveInlineTargetHref (state : TraverseState) (inlineKey : String)
    (target : Target) : Except String String := do
  match target with
  | .equation sectionTag key _ =>
    let data ← getEquationSectionBindingData state sectionTag key
    match data.target with
    | .bound _ | .index _ | .definition _ =>
      let link ← state.resolveDomainObject equationBindingDomain
        s!"{data.equationKey}:{data.bindingIndex}"
      pure s!"{link.relativeLink}-{data.bindingIndex}"
    | .target target => resolveInlineTargetHref state inlineKey target
    | .oneOf _ => throw <| inlineOneOfError inlineKey
  | _ => resolveTargetHref state target

#guard
  inlineOneOfError "x" ==
    "inline: 'x' has several targets here; bind the one this sentence means"

#guard
  let state := TraverseState.initialize ({} : HtmlAssets)
  match resolveTargetHref state (.equation "symbols-self-eq" "x" "x") with
  | .error error => error == noEquationForKey "symbols-self-eq" "x"
  | .ok _ => false

private def isEquationReference : BindingTarget → Bool
  | .target (.equation ..) => true
  | .oneOf targets => targets.any fun
    | .equation .. => true
    | _ => false
  | _ => false

block_extension Block.linkedEquation (equation : EquationData) where
  data := toJson equation

  traverse id data _contents := do
    if let .ok equation := fromJson? (α := EquationData) data then
      let path ← (·.path) <$> read
      let _ ← Verso.Genre.Manual.externalTag id path s!"eq-{id}"
      let bindings := equation.bindings.toArray
      if let some sectionTag := equation.sectionTag? then
        for index in [:bindings.size] do
          let binding := bindings[index]!
          if !isEquationReference binding.target then
            let key := equationSectionBindingKey sectionTag binding.key
            let bindingData : EquationSectionBindingData := {
              equationKey := equation.equationKey
              bindingIndex := index
              target := binding.target
            }
            modify fun state =>
              state.saveDomainObject equationSectionBindingDomain key id
                |>.saveDomainObjectData equationSectionBindingDomain key (toJson bindingData)
      for index in [:bindings.size] do
        let binding := bindings[index]!
        if binding.target matches .bound _ | .index _ | .definition _ then
          modify fun state => state.saveDomainObject equationBindingDomain
            s!"{equation.equationKey}:{index}" id
    pure none

  toTeX :=
    open Verso.Output.TeX in
    some <| fun _goI _goB _id data _blocks => do
      match fromJson? (α := EquationData) data with
      | .error error =>
        IO.println s!"equation: error deserializing TeX data: {error}"
        pure .empty
      | .ok equation =>
        pure <| .seq <| (equation.lines.map fun line => .raw ("\\[" ++ line ++ "\\]")).toArray

  extraCss := [linkedEquationCss]
  extraJs := [linkedEquationJs]

  toHtml :=
    open Verso.Doc.Html in
    open Verso.Output.Html in
    some <| fun _goI _goB id data _blocks => do
      match fromJson? (α := EquationData) data with
      | .error error =>
        reportError s!"equation: error deserializing HTML data: {error}"
        pure .empty
      | .ok equation => do
        let st : TraverseState ← HtmlT.state
        let baseId := (st.resolveId id).map (·.htmlId.toString) |>.getD s!"eq-{id}"
        let bindings := equation.bindings.toArray
        let resolveTargetHref' := fun target => do
          match resolveTargetHref st target with
          | .ok href => pure href
          | .error error =>
            reportError s!"equation: {error}"
            pure "#"
        let mut hrefs := #[]
        let mut alternativeHrefs : Array (Array String) := #[]
        for index in [:bindings.size] do
          let href ← match bindings[index]!.target with
            | .target target =>
              alternativeHrefs := alternativeHrefs.push #[]
              resolveTargetHref' target
            | .oneOf targets => do
              let resolved ← targets.toArray.mapM resolveTargetHref'
              if resolved.isEmpty then
                reportError "equation: oneOf has no resolved alternatives"
                alternativeHrefs := alternativeHrefs.push #[]
                pure "#"
              else
                alternativeHrefs := alternativeHrefs.push resolved
                pure resolved[0]!
            | .bound _ | .index _ | .definition _ =>
              alternativeHrefs := alternativeHrefs.push #[]
              match st.resolveId id with
              | none =>
                reportError "equation: no link target for local symbol"
                pure "#"
              | some link =>
                let pagePath := (link.relativeLink.splitOn "#").head!
                pure s!"{pagePath}#{baseId}-{index}"
          hrefs := hrefs.push href
        let mut children : Array Html := #[]
        for lineIndex in [:equation.lines.length] do
          let lineMatches := equation.ranges.toArray.filter (·.lineIndex == lineIndex)
          let line := equation.lines[lineIndex]!
          let linkedLine ← match rewriteLine line lineMatches baseId with
            | .ok linkedLine => pure linkedLine
            | .error error =>
              reportError error
              pure line
          children := children.push <| .element "span"
            #[("class", "smm-eq-line"), ("data-symbol-links", toString lineMatches.size),
              ("data-tex", linkedLine)]
            (fallbackMathHtml line lineMatches hrefs)
        for index in [:bindings.size] do
          children := children.push <| .element "a"
            #[("class", "smm-eq-target"), ("data-eq", baseId), ("data-k", toString index),
              ("href", hrefs[index]!), ("hidden", "hidden")]
            (.text "")
        let mut whereRows : Array Html := #[]
        for bindingIndex in [:bindings.size] do
          let binding := bindings[bindingIndex]!
          let symbol : Html := .element "span" #[("class", "smm-eq-symbol")] (.text binding.key)
          let (label, attrs) ← match binding.target with
            | .target (.domain _ _ description) =>
              pure (.element "a" #[("href", hrefs[bindingIndex]!)] (.text description), #[])
            | .target (.url _ name) =>
              pure (.element "a" #[("href", hrefs[bindingIndex]!)]
                (.element "code" #[] (.text name)), #[])
            | .target (.equation _ _ name) =>
              pure (.element "a" #[("href", hrefs[bindingIndex]!)]
                (.element "code" #[] (.text name)), #[])
            | .oneOf targets => do
              let mut alternatives : Array Html := #[.text "one of "]
              for alternativeIndex in [:targets.length] do
                if alternativeIndex > 0 then alternatives := alternatives.push (.text ", ")
                let target := targets[alternativeIndex]!
                let label : Html := match target with
                  | .domain _ _ description => .text description
                  | .url _ name => .element "code" #[] (.text name)
                  | .equation _ _ name => .element "code" #[] (.text name)
                alternatives := alternatives.push <| .element "a"
                  #[("href", alternativeHrefs[bindingIndex]![alternativeIndex]!)] label
              pure (.seq alternatives, #[])
            | .bound description | .index description | .definition description =>
              pure (.text description, #[("id", s!"{baseId}-{bindingIndex}")])
          whereRows := whereRows.push <| .element "li" attrs
            (.seq #[symbol, .text " — ", label])
        children := children.push <| .element "ul" #[("class", "smm-eq-where")] (.seq whereRows)
        pure <| .element "div" (#[("class", "smm-eq")] ++ st.htmlId id) (.seq children)

inline_extension Inline.linkedMath (math : InlineMathData) where
  data := toJson math
  extraCss := [linkedEquationCss]
  extraJs := [linkedEquationJs]
  traverse _id _data _contents := pure none
  toTeX :=
    open Verso.Output.TeX in
    some <| fun _go _id data _contents => do
      match fromJson? (α := InlineMathData) data with
      | .ok math => pure <| .raw s!"\\({math.source}\\)"
      | .error error =>
        IO.println s!"inline math: error deserializing TeX data: {error}"
        pure .empty
  toHtml :=
    open Verso.Doc.Html in
    open Verso.Output.Html in
    some <| fun _go id data _contents => do
      match fromJson? (α := InlineMathData) data with
      | .error error =>
        reportError s!"inline math: error deserializing HTML data: {error}"
        pure .empty
      | .ok math => do
        let st : TraverseState ← HtmlT.state
        let placeholderId := s!"inline-{id}"
        let resolveTarget := fun key target => do
          match resolveInlineTargetHref st key target with
          | .ok href => pure href
          | .error error =>
            reportError error
            pure "#"
        let used := math.ranges.foldl (fun indices matchInfo =>
          if indices.contains matchInfo.bindingIndex then indices
          else indices.push matchInfo.bindingIndex) #[]
        let mut hrefs := Array.replicate math.bindings.length "#"
        for index in used do
          let binding := math.bindings[index]!
          let href ← match binding.target with
            | .bound _ | .index _ | .definition _ =>
              match binding.origin? with
              | none =>
                reportError s!"inline math: no equation target for local symbol '{binding.key}'"
                pure "#"
              | some origin =>
                match st.resolveDomainObject equationBindingDomain
                    s!"{origin.equationKey}:{origin.bindingIndex}" with
                | .ok link => pure s!"{link.relativeLink}-{origin.bindingIndex}"
                | .error error =>
                  reportError s!"inline math: no equation row for '{binding.key}': {error}"
                  pure "#"
            | .target target => resolveTarget binding.key target
            | .oneOf _ =>
              reportError (inlineOneOfError binding.key)
              pure "#"
          hrefs := hrefs.set! index href
        let linked ← match rewriteLine math.source math.ranges.toArray placeholderId with
          | .ok linked => pure linked
          | .error error =>
            reportError error
            pure math.source
        let anchors := used.map fun index =>
          Html.element "a"
            #[("class", "smm-eq-target"), ("data-eq", placeholderId),
              ("data-k", toString index), ("href", hrefs[index]!), ("hidden", "hidden")]
            (.text "")
        pure <| .element "span"
          #[("class", "smm-m"), ("data-tex", linked),
            ("data-symbol-links", toString math.ranges.length)]
          (.seq (#[(fallbackMathHtml math.source math.ranges.toArray hrefs)] ++ anchors))

def inlineMathRole : RoleExpanderOf Unit
  | (), inlines => do
    let #[inline] := inlines
      | throwError "inline math: expected one code span"
    let some (.code code) := InlineView.of inline
      | throwErrorAt inline "inline math: expected TeX in a code span"
    let source := code.getVersoCode
    let tokens := tokenize source
    if tokens.isEmpty then throwError "no symbols; use $`…``"
    let bindings ← visibleBindings
    let equationBindings := bindings.map fun binding =>
      { key := binding.key, target := binding.target : EquationBinding }
    let ranges ← match matchInlineSymbolsE source equationBindings.toList with
      | .ok ranges => pure ranges
      | .error error => throwError error
    for matchInfo in ranges do
      let binding := equationBindings[matchInfo.bindingIndex]!
      if let .oneOf _ := binding.target then
        throwError s!"inline: '{binding.key}' has several targets here; bind the one this sentence means"
    if Informal.MathLint.enabled (← getOptions) then
      if let some failure ← Informal.MathLint.lint? { mode := .inline, source } then
        throwError s!"inline math: the TeX does not render under KaTeX: {failure.reason}\n{source}"
      let linked ← match wrapMatches source ranges.toArray
          (fun matchInfo symbol =>
            "{\\href{#smm-eq-inline-" ++ toString matchInfo.bindingIndex ++ "}{" ++ symbol ++ "}}") with
        | .ok linked => pure linked
        | .error error => throwError error
      if let some failure ← Informal.MathLint.lint? { mode := .inline, source := linked } then
        throwError s!"inline math: linked TeX does not render under KaTeX: {failure.reason}\n{linked}"
    let data : InlineMathData := { source, bindings := bindings.toList, ranges }
    `(Verso.Doc.Inline.other
      (LinkedEquations.Inline.linkedMath $(quote data)) #[])

/-! ## Defining lines

A display line defines a symbol when that symbol stands alone left of the line's first
top-level `=`, optionally indexed (`x[t] =`) or in a parenthesized tuple (`(a, b) =`). -/

/-- The tag of the section an equation is written in. -/
structure SectionTag where
  tag : String
deriving Inhabited, BEq, Repr

/-- How one display line reads. -/
inductive LineReading where
  /-- The line defines `defined` from the symbols in `uses`. -/
  | defines (defined : List EquationBinding) (uses : List EquationBinding)
  /-- The line states a relation between `mentions` and defines nothing. -/
  | states (mentions : List EquationBinding)
deriving Inhabited, BEq

def LineReading.defined : LineReading → List EquationBinding
  | .defines defined _ => defined
  | .states _ => []

def LineReading.symbols : LineReading → List EquationBinding
  | .defines defined uses => defined ++ uses
  | .states mentions => mentions

/-- Every `:::equation` of the book, in elaboration order within a module. -/
initialize equationRegistry : SimplePersistentEnvExtension EquationData (Array EquationData) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun state entry => state.push entry
    addImportedFn := fun imports => imports.foldl (· ++ ·) #[]
  }

private def firstTopLevelEquals (chars : Array Char) : Option Nat := Id.run do
  let mut depth := 0
  let mut index := 0
  while index < chars.size do
    let char := chars[index]!
    if char == '\\' then
      index := index + 2
    else
      if char == '=' && depth == 0 then return some index
      if char == '{' || char == '(' || char == '[' then depth := depth + 1
      else if char == '}' || char == ')' || char == ']' then depth := depth - min depth 1
      index := index + 1
  return none

/-- The `[...]` index written directly after a symbol, if any. -/
private def indexTextAfter (chars : Array Char) (stop : Nat) : Option String := Id.run do
  if chars[stop]? != some '[' then return none
  let mut depth := 1
  let mut index := stop + 1
  let mut text := ""
  while index < chars.size && depth > 0 do
    let char := chars[index]!
    if char == '[' then depth := depth + 1
    else if char == ']' then depth := depth - 1
    if depth > 0 then text := text.push char
    index := index + 1
  return some text

/-- Whether the left side holds only its symbols, their indices, bound arguments, and tuple
punctuation. `defined` are the defined occurrences and `quantified` the bound-variable ones. -/
private def leftSideIsBare (chars : Array Char) (equals : Nat)
    (defined quantified : Array EquationMatch) : Bool := Id.run do
  let mut index := 0
  let mut opened := false
  let mut seenSymbol := false
  while index < equals do
    let char := chars[index]!
    if let some matchInfo := defined.find? (·.start == index) then
      seenSymbol := true
      index := matchInfo.stop
    else if let some matchInfo := quantified.find? (·.start == index) then
      index := matchInfo.stop
    else if char == '[' then
      let mut depth := 1
      index := index + 1
      while index < equals && depth > 0 do
        if chars[index]! == '[' then depth := depth + 1
        else if chars[index]! == ']' then depth := depth - 1
        index := index + 1
    else if char == '_' then
      index := max (index + 1) (texArgumentEnd chars (skipTeXSpaces chars (index + 1)))
    else if startsAt chars index "\\forall" then
      index := index + "\\forall".length
    else if let some spacingStop := skipSpacingCommand? chars index equals then
      index := spacingStop
    else if startsAt chars index "\\begin{aligned}" then
      index := index + "\\begin{aligned}".length
    else if char == '(' then
      if seenSymbol then
        -- The argument list of a defined function holds bound variables only.
        index := index + 1
        while index < equals && chars[index]! != ')' do
          if let some matchInfo := quantified.find? (·.start == index) then
            index := matchInfo.stop
          else if chars[index]! == ' ' || chars[index]! == ',' then
            index := index + 1
          else
            return false
      else
        opened := true
        index := index + 1
    else if char == ' ' || char == '\t' || char == '\n' || char == '&' ||
        char == ')' || char == ',' then
      index := index + 1
    else
      return false
  return defined.size == 1 || opened

/-- Whether occurrences of one symbol on a left side are told apart by distinct indices. -/
private def occurrencesAreDistinct (chars : Array Char) (defined : Array EquationMatch) :
    Bool :=
  defined.all fun matchInfo =>
    let sameSymbol := defined.filter (·.bindingIndex == matchInfo.bindingIndex)
    sameSymbol.size == 1 ||
      (indexTextAfter chars matchInfo.stop).isSome &&
        (sameSymbol.filter fun other =>
          indexTextAfter chars other.stop == indexTextAfter chars matchInfo.stop).size == 1

private def readLine (bindings : Array EquationBinding) (line : String)
    (lineMatches : Array EquationMatch) : LineReading := Id.run do
  let chars := line.toList.toArray
  let bindingsOf := fun (selected : Array EquationMatch) =>
    (selected.foldl (fun indices matchInfo =>
      if indices.contains matchInfo.bindingIndex then indices
      else indices.push matchInfo.bindingIndex) #[]).toList.filterMap (bindings[·]?)
  let isQuantified := fun (matchInfo : EquationMatch) =>
    match bindings[matchInfo.bindingIndex]? with
    | some { target := .bound _, .. } => true
    | _ => false
  let mentions := bindingsOf lineMatches
  let some equals := firstTopLevelEquals chars | return .states mentions
  let leftMatches := lineMatches.filter (·.stop ≤ equals)
  let quantified := leftMatches.filter isQuantified
  let definedMatches := leftMatches.filter fun matchInfo =>
    !isQuantified matchInfo && !occursInArrayOrSubscript line matchInfo
  let defined := bindingsOf definedMatches
  if defined.isEmpty || !occurrencesAreDistinct chars definedMatches ||
      !leftSideIsBare chars equals definedMatches quantified then
    return .states mentions
  let isDefined := fun (matchInfo : EquationMatch) =>
    definedMatches.any (·.bindingIndex == matchInfo.bindingIndex)
  let boundHere := lineMatches.filter fun matchInfo =>
    isDefined matchInfo && occursInBinder line matchInfo
  let useMatches := lineMatches.filter fun matchInfo =>
    !definedMatches.contains matchInfo &&
      !boundHere.any (·.bindingIndex == matchInfo.bindingIndex)
  return .defines defined (bindingsOf useMatches)

/-- The reading of each display line of an equation, in order. -/
def readLines (equation : EquationData) : List LineReading :=
  (List.range equation.lines.length).map fun lineIndex =>
    readLine equation.bindings.toArray equation.lines[lineIndex]!
      (equation.ranges.toArray.filter (·.lineIndex == lineIndex))

/-- The readings of every equation registered in a section, in order. -/
def sectionReadings (env : Environment) (sectionTag : SectionTag) : List LineReading :=
  ((equationRegistry.getState env).filter (·.sectionTag? == some sectionTag.tag)).toList.flatMap
    readLines

/-- Reads a TeX block against its bindings as the `:::equation` directive does. -/
def readEquation (tex : String) (bindings : List EquationBinding) :
    Except String (List LineReading) := do
  let lines := (splitEquationLines tex).toList
  let ranges ← checkEquationBindings lines bindings
  return readLines { equationKey := "", lines, bindings, ranges }

private def readsAsDefinition (tex : String) (bindings : List (String × BindingTarget)) : Bool :=
  let equationBindings := bindings.map fun (key, target) =>
    { key, target : EquationBinding }
  match readEquation tex equationBindings with
  | .ok [reading] =>
    match reading with
    | .defines .. => true
    | .states .. => false
  | _ => false

#guard ["~x=1", r##"\hspace{1em} x=1"##, r##"\ x=1"##, r##"x\ =1"##].all fun tex =>
  let bindings := [("x", .definition "spacing")]
  equationCheckSucceeds tex bindings && readsAsDefinition tex bindings
#guard [r##"\ x=1"##, r##"x\ =1"##].all fun tex =>
  startsDefinition "x" tex &&
    equationCheckSucceeds tex [("x", .definition "explicit space")] &&
    readsAsDefinition tex [("x", .definition "explicit space")]

def equationDirective (resolver : Resolver) : DirectiveExpanderOf Unit
  | _, contents => do
    let equation ← parseEquation resolver contents
    let bindings := equation.bindings.toArray
    let scopeBindings : List ScopeBinding := (List.range bindings.size).map fun index =>
      let binding := bindings[index]!
      let localBinding := match binding.target with
        | .bound .. | .index .. | .definition .. => true
        | _ => false
      {
        key := binding.key
        target := binding.target
        origin? := if localBinding then
          some ⟨equation.equationKey, index⟩
        else none
      }
    registerBindings scopeBindings
    modifyEnv fun env => equationRegistry.addEntry env equation
    `(Verso.Doc.Block.other
      (LinkedEquations.Block.linkedEquation
        $(quote equation)) #[])

private def hasSymbolToken (tex : String) : Bool :=
  (tokenize tex).any fun token => !token.optional

abbrev TechnicalPart :=
  Lean.Doc.Part Verso.Genre.Manual.Inline Verso.Genre.Manual.Block
    Verso.Genre.Manual.PartMetadata

structure PlainMathExemption where
  chapter : String
  tex : String
deriving Inhabited, Repr, BEq

private def isExemptPlainMath (exemptions : Array PlainMathExemption)
    (chapter tex : String) : Bool :=
  exemptions.any fun exemption =>
    exemption.chapter == chapter && exemption.tex == tex

private partial def auditInlineMath (chapterLabel sectionLabel : String)
    (exemptions : Array PlainMathExemption)
    (inline : Lean.Doc.Inline Verso.Genre.Manual.Inline) : Array String := Id.run do
  let mut result := #[]
  let mut sources := #[]
  match inline with
  | .math .inline source => sources := sources.push source
  | .other extension contents =>
    if extension.name == ``Informal.Math.Inline.bpMath then
      if let .ok math := fromJson? (α := Informal.Math.BpMathData) extension.data then
        if math.mode == .inline then sources := sources.push math.source
    for child in contents do
      result := result ++ auditInlineMath chapterLabel sectionLabel exemptions child
  | .emph contents | .bold contents | .concat contents | .link contents _ |
    .footnote _ contents =>
    for child in contents do
      result := result ++ auditInlineMath chapterLabel sectionLabel exemptions child
  | _ => pure ()
  for source in sources do
    if hasSymbolToken source && !isExemptPlainMath exemptions chapterLabel source then
      result := result.push s!"{sectionLabel}: `{source}`"
  pure result

private partial def auditBlockMath (chapterLabel sectionLabel : String)
    (exemptions : Array PlainMathExemption)
    (block : Lean.Doc.Block Verso.Genre.Manual.Inline Verso.Genre.Manual.Block) :
    Array String := Id.run do
  let mut result := #[]
  match block with
  | .para contents =>
    for inline in contents do
      result := result ++ auditInlineMath chapterLabel sectionLabel exemptions inline
  | .ul items | .ol _ items =>
    for item in items do
      for child in item.contents do
        result := result ++ auditBlockMath chapterLabel sectionLabel exemptions child
  | .dl items =>
    for item in items do
      for inline in item.term do
        result := result ++ auditInlineMath chapterLabel sectionLabel exemptions inline
      for child in item.desc do
        result := result ++ auditBlockMath chapterLabel sectionLabel exemptions child
  | .blockquote blocks | .concat blocks | .other _ blocks =>
    for child in blocks do
      result := result ++ auditBlockMath chapterLabel sectionLabel exemptions child
  | .code _ => pure ()
  pure result

private partial def auditPartMath (chapterLabel parent : String)
    (exemptions : Array PlainMathExemption) (part : TechnicalPart) :
    Array String := Id.run do
  let sectionLabel := if parent.isEmpty then part.titleString else s!"{parent} > {part.titleString}"
  let chapterLabel := if chapterLabel.isEmpty then part.titleString else chapterLabel
  let mut result := #[]
  for inline in part.title do
    result := result ++ auditInlineMath chapterLabel sectionLabel exemptions inline
  for block in part.content do
    result := result ++ auditBlockMath chapterLabel sectionLabel exemptions block
  for child in part.subParts do
    let childChapter := if parent.isEmpty && chapterLabel == part.titleString then
      child.titleString else chapterLabel
    result := result ++ auditPartMath childChapter sectionLabel exemptions child
  pure result

/-- Lists symbol-bearing inline math that should use the linked `{m}` role. -/
def auditPlainMath (part : TechnicalPart)
    (exemptions : Array PlainMathExemption := #[]) : Array String :=
  auditPartMath "" "" exemptions part

#guard (auditPlainMath
  { title := #[], titleString := "audit test", metadata := none,
    content := #[.para #[.math .inline "40°", .math .inline "10^{-2}",
      .math .inline "x", .math .inline "α"]], subParts := #[] }) ==
    #["audit test: `x`", "audit test: `α`"]

#guard (auditPlainMath
  { title := #[], titleString := "digit accent", metadata := none,
    content := #[.para #[.math .inline "0.\\overline{3}"]], subParts := #[] }).isEmpty

#guard (auditPlainMath
  { title := #[], titleString := "operator text", metadata := none,
    content := #[.para #[.math .inline "\\operatorname{arg\\,min}"]], subParts := #[] }).isEmpty

end LinkedEquations
