import Lean
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Parser
import LinkedEquations
import Verso
import VersoManual

open Lean
open Verso
open Verso Doc Elab
open Verso.Genre
open Verso.Genre.Manual
open Verso.Output
open LinkedEquations

private def testResolver : Resolver :=
  { resolve := fun kind args => do
      match kind, args with
      | "api", ["X"] => pure <| some <| .url "api/X.html#X" "X"
      | "kind", ["K"] => pure <| some <| .url "api/K.html#K" "K"
      | "kind", ["A"] => pure <| some <| .url "api/A.html#A" "A"
      | "kind", ["B"] => pure <| some <| .url "api/B.html#B" "B"
      | _, _ => pure none }

@[directive]
def equation : DirectiveExpanderOf Unit :=
  equationDirective testResolver

@[directive]
def symbols : DirectiveExpanderOf Unit :=
  symbolsDirective testResolver

@[role]
def m : RoleExpanderOf Unit :=
  inlineMathRole

#docs (Verso.Genre.Manual) linkedEquationRenderFixture "Linked equation render fixture" :=
:::::::
# Parent
%%%
tag := "render-parent"
%%%
:::symbols
```
p = api X
```
:::
## Child
CHILD-MATH-MARKER {m}`p`

# Forward reference
%%%
tag := "render-forward"
%%%
:::symbols
```
x = eq future-equation
```
:::
FORWARD-MATH-MARKER {m}`x`

# API link
%%%
tag := "render-api"
%%%
:::symbols
```
q = api X
r = kind K
```
:::
API-MATH-MARKER {m}`q`
KIND-MATH-MARKER {m}`r`

# Wrapped math atom
%%%
tag := "render-wrapped-math-atom"
%%%
:::symbols
```
f = api X
```
:::
WRAPPED-MATH-ATOM-MARKER {m}`\mathop{f}`

# Wrapped indexed math atom
%%%
tag := "render-wrapped-indexed-math-atom"
%%%
:::symbols
```
f_i = api X
```
:::
WRAPPED-INDEXED-MATH-ATOM-MARKER {m}`\mathop{f}_i`

# Future equation
%%%
tag := "future-equation"
%%%
FUTURE-EQUATION-TARGET-MARKER
:::equation
```
x = 1
```
```
x = def "future equation definition"
```
:::

# Operator symbol
%%%
tag := "operator-symbol"
%%%
:::symbols
```
\operatorname{arg\,min} = api X
```
:::
{m}`\operatorname{arg\,min}`

# Limited operator
%%%
tag := "limited-operator"
%%%
:::symbols
```
\operatorname{arg\,min} = api X
x = kind K
f = kind A
```
:::
{m}`\operatorname{arg\,min}\limits_{x} f`

# Unbound limited operator
%%%
tag := "unbound-limited-operator"
%%%
:::symbols
```
x = kind B
g = kind A
```
:::
{m}`\operatorname{arg\,min}\limits_{x} g`

# Embedded math in font group
%%%
tag := "embedded-font-math"
%%%
:::symbols
```
t = api X
```
:::
EMBEDDED-FONT-MATH-MARKER {m}`\textbf{for \(t>0\)}`

# Recursive embedded math in nested text groups
%%%
tag := "recursive-embedded-text-math"
%%%
:::symbols
```
t = api X
```
:::
EMBEDDED-RECURSIVE-MATH-MARKER {m}`\text{when \textbf{$t>0$}}`

# Dimension spacing
%%%
tag := "dimension-spacing"
%%%
DIMENSION-SPACING-MARKER
:::equation
```
\hspace{1em} x=1
\kern1em x=1
\mkern2mu x=1
\hskip1em x=1
```
```
x = def "dimension spacing"
```
:::

# No-JavaScript fallback links
%%%
tag := "fallback-links"
%%%
FALLBACK-DISPLAY-MARKER
:::equation
```
x + y = 1
```
```
x = api X
y = kind K
```
:::
FALLBACK-INLINE-MARKER {m}`x + y`

# oneOf kind targets
%%%
tag := "one-of-kind-render"
%%%
:::equation
```
z = 1
```
```
z = oneOf kind A | kind B
```
:::
:::::::

private abbrev ManualPart :=
  Lean.Doc.Part Verso.Genre.Manual.Inline Verso.Genre.Manual.Block
    Verso.Genre.Manual.PartMetadata

private def recordingLogger (messages : IO.Ref (Array LogMessage)) : Logger IO :=
  { log severity text loc := messages.modify (·.push { severity, text, loc })
    errors := do
      pure ((← messages.get).filter fun message =>
        match message.severity with
        | .error => true
        | .warning => false)
    warnings := do
      pure ((← messages.get).filter fun message =>
        match message.severity with
        | .error => false
        | .warning => true) }

private def writeApiFixturePages (site : System.FilePath) : IO Unit := do
  IO.FS.createDirAll (site / "api")
  for (page, anchor) in
      #[("X.html", "X"), ("K.html", "K"), ("A.html", "A"), ("B.html", "B")] do
    IO.FS.writeFile (site / "api" / page)
      s!"<html><body><div id=\"{anchor}\"></div></body></html>"

private def renderMultiDocument
    (doc : ManualPart) (check : System.FilePath → Array LogMessage → IO Unit) : IO Unit := do
  IO.FS.withTempDir fun destination => do
    let site := destination / "html-multi"
    writeApiFixturePages site
    let messages ← IO.mkRef #[]
    let logger := recordingLogger messages
    let cfg : RenderConfig := { destination, htmlDepth := 3, features := {} }
    let (part, state) ← (traverseHtmlMulti cfg doc).run extension_impls% |>.run logger
    emitXrefsJson site state
    (emitHtmlMulti cfg part state).run extension_impls% |>.run logger
    check site (← messages.get)

private def hasSubstring (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def textAfter (text marker : String) : Option String := do
  let parts := text.splitOn marker
  if parts.length ≤ 1 then none
  else some <| String.intercalate marker (parts.drop 1)

private def textBefore (text marker : String) : Option String :=
  (text.splitOn marker).head?

private def textBeforeTagEnd (text : String) : Option String := Id.run do
  let mut insideQuotes := false
  let mut result := #[]
  for char in text.toList do
    if char == '"' then
      insideQuotes := !insideQuotes
    else if char == '>' && !insideQuotes then
      return some (String.ofList result.toList)
    result := result.push char
  return none

private def afterTagEnd (text : String) : Option String := do
  let tag ← textBeforeTagEnd text
  textAfter text (tag ++ ">")

private def replaceText (text marker replacement : String) : String :=
  String.intercalate replacement (text.splitOn marker)

private def htmlUnescape (text : String) : String :=
  replaceText
    (replaceText
      (replaceText
        (replaceText
          (replaceText
            (replaceText text "&quot;" "\"")
            "&#39;" "'")
          "&apos;" "'")
        "&lt;" "<")
      "&gt;" ">")
    "&amp;" "&"

private def attributeValue (tag name : String) : Option String := do
  let value ← textAfter tag s!"{name}=\""
  let value ← textBefore value "\""
  pure (htmlUnescape value)

private def htmlTextContent (html : String) : String := Id.run do
  let mut text := #[]
  let mut insideTag := false
  let mut insideQuotes := false
  for char in html.toList do
    if insideTag then
      if char == '"' then
        insideQuotes := !insideQuotes
      else if char == '>' && !insideQuotes then
        insideTag := false
    else if char == '<' then
      insideTag := true
    else
      text := text.push char
  return htmlUnescape <| String.ofList text.toList

private def fallbackAnchorValues (html : String) : Array (String × String) := Id.run do
  let mut values := #[]
  for rest in (html.splitOn "<a class=\"smm-eq-fallback\"").drop 1 do
    let some tag := textBeforeTagEnd rest
      | continue
    let some href := attributeValue tag "href"
      | continue
    let some afterTag := afterTagEnd rest
      | continue
    let some contents := textBefore afterTag "</a>"
      | continue
    values := values.push (href, htmlTextContent contents)
  return values

private def hiddenTargetHrefs (html : String) : Array (String × String) := Id.run do
  let mut values := #[]
  for rest in (html.splitOn "<a class=\"smm-eq-target\"").drop 1 do
    let some tag := textBeforeTagEnd rest
      | continue
    let some bindingIndex := attributeValue tag "data-k"
      | continue
    let some href := attributeValue tag "href"
      | continue
    values := values.push (bindingIndex, href)
  return values

private def placeholderBindingIndices (dataTex : String) : Array String := Id.run do
  let mut values := #[]
  let mut rest := dataTex
  let mut searching := true
  while searching do
    let some afterPrefix := textAfter rest "{#smm-eq-"
      | break
    let some placeholder := textBefore afterPrefix "}"
      | break
    if let some bindingIndex := (placeholder.splitOn "-").getLast? then
      values := values.push bindingIndex
    match textAfter afterPrefix "}" with
    | some afterPlaceholder => rest := afterPlaceholder
    | none => searching := false
  return values

private def spanDataTexValues (html marker : String) : Array String := Id.run do
  let mut rest := html
  let mut values := #[]
  let mut searching := true
  while searching do
    match textAfter rest marker with
    | none => searching := false
    | some afterStart =>
      match textBeforeTagEnd afterStart with
      | none => searching := false
      | some tag =>
        values := values.push <| (attributeValue tag "data-tex").getD ""
        match textAfter afterStart "</span>" with
        | none => searching := false
        | some afterSpan => rest := afterSpan
  values

private def spanWithClassAndSource (html className source : String) :
    Option (String × String) := Id.run do
  let opening := s!"<span class=\"{className}\""
  for rest in (html.splitOn opening).drop 1 do
    let some tagTail := textBeforeTagEnd rest | continue
    let some afterTag := afterTagEnd rest | continue
    let some contents := textBefore afterTag "</span>" | continue
    if htmlTextContent contents == source then
      return some (s!"class=\"{className}\"{tagTail}", contents)
  return none

private def equationContainerAfterMarker (html marker : String) : Option String := do
  let afterMarker ← textAfter html marker
  let afterOpening ← textAfter afterMarker "<div class=\"smm-eq\""
  let afterTag ← afterTagEnd afterOpening
  textBefore afterTag "</div>"

private def equationDataTexAfterMarker (html marker : String) : Array String := Id.run do
  spanDataTexValues ((textAfter html marker).getD "") "<span class=\"smm-eq-line\""

private def hasPrefix (text markerPrefix : String) : Bool :=
  (text.splitOn markerPrefix).head? == some ""

private partial def htmlFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut files := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      files := files ++ (← htmlFiles entry.path)
    else if entry.path.extension == some "html" then
      files := files.push entry.path
  return files

private def pageWithMarker (site : System.FilePath) (marker : String) :
    IO (System.FilePath × String) := do
  for path in ← htmlFiles site do
    let html ← IO.FS.readFile path
    if hasSubstring html marker then return (path, html)
  throw <| IO.userError s!"rendered page does not contain marker '{marker}'"

private def inlineHref (html symbol : String) : Option String := do
  let inline ← (html.splitOn "class=\"smm-m\"").drop 1 |>.findSome? fun span => do
    let contents ← textAfter span "\">"
    let contents ← textBefore contents "</span>"
    if htmlTextContent contents == symbol &&
        hasSubstring contents "<a class=\"smm-eq-target\"" then
      some contents
    else
      none
  let target ← textAfter inline "<a class=\"smm-eq-target\""
  let afterHref ← textAfter target "href=\""
  textBefore afterHref "\""

private def inlineSpanWithTexPrefix (html source requiredPrefix : String) :
    Option (String × String) := Id.run do
  for rest in (html.splitOn "<span class=\"smm-m\"").drop 1 do
    let some tag := textBeforeTagEnd rest | continue
    let some afterTag := textAfter rest s!"{tag}>" | continue
    let some contents := textBefore afterTag "</span>" | continue
    let some tex := attributeValue tag "data-tex" | continue
    if htmlTextContent contents == source &&
        hasSubstring contents "<a class=\"smm-eq-target\"" &&
        tex.startsWith requiredPrefix then
      return some (tex, contents)
  return none

private def inlineSpanWithDataTexPrefix
    (html texPrefix : String) : Option (String × String) := Id.run do
  for rest in (html.splitOn "<span class=\"smm-m\"").drop 1 do
    let some tag := textBeforeTagEnd rest | continue
    let some afterTag := textAfter rest s!"{tag}>" | continue
    let some contents := textBefore afterTag "</span>" | continue
    let some tex := attributeValue tag "data-tex" | continue
    if tex.startsWith texPrefix then
      return some (tex, contents)
  return none

private def inlineSpanWithTexPrefixOnSite
    (site : System.FilePath) (source requiredPrefix : String) :
    IO (System.FilePath × String × String) := do
  for path in ← htmlFiles site do
    let html ← IO.FS.readFile path
    if let some (tex, contents) := inlineSpanWithTexPrefix html source requiredPrefix then
      return (path, tex, contents)
  throw <| IO.userError s!"rendered math span for '{source}' was not found"

private def inlineSpanWithDataTexPrefixOnSite
    (site : System.FilePath) (texPrefix : String) :
    IO (System.FilePath × String × String) := do
  for path in ← htmlFiles site do
    let html ← IO.FS.readFile path
    if let some (tex, contents) := inlineSpanWithDataTexPrefix html texPrefix then
      return (path, tex, contents)
  throw <| IO.userError s!"rendered math data-tex starting with '{texPrefix}' was not found"

private def isPageRelativeHref (href : String) : Bool :=
  let schemeCandidate := String.ofList <| href.toList.takeWhile
    (fun char => char != '/' && char != '?' && char != '#')
  !href.startsWith "/" && (schemeCandidate.splitOn ":").length == 1

private def assertFallbackLinks
    (label source tag contents targetHtml : String)
    (expectedSymbols expectedHrefs : Array String) : IO Unit := do
  let some dataTex := attributeValue tag "data-tex"
    | throw <| IO.userError s!"{label} fallback is missing data-tex"
  let some expectedCount := attributeValue tag "data-symbol-links"
    | throw <| IO.userError s!"{label} fallback is missing data-symbol-links"
  let fallbackLinks := fallbackAnchorValues contents
  unless expectedCount == toString fallbackLinks.size do
    throw <| IO.userError
      s!"{label} fallback count expected {expectedCount}, got {fallbackLinks.size}"
  for (href, _) in fallbackLinks do
    unless isPageRelativeHref href do
      throw <| IO.userError s!"{label} fallback href '{href}' is not page-relative"
  let fallbackSymbols := fallbackLinks.map (·.2)
  unless fallbackSymbols == expectedSymbols do
    throw <| IO.userError
      s!"{label} fallback symbols expected {expectedSymbols}, got {fallbackSymbols}"
  unless htmlTextContent contents == source do
    throw <| IO.userError
      s!"{label} fallback text does not reproduce the TeX source '{source}'"
  let bindingIndices := placeholderBindingIndices dataTex
  unless bindingIndices.size == fallbackLinks.size do
    throw <| IO.userError
      s!"{label} fallback has {fallbackLinks.size} links but {bindingIndices.size} TeX targets"
  let hiddenTargets := hiddenTargetHrefs targetHtml
  for index in [:fallbackLinks.size] do
    let bindingIndex := bindingIndices[index]!
    let expectedHref := expectedHrefs[index]!
    let matchingTargets := hiddenTargets.filter fun target => target.1 == bindingIndex
    unless matchingTargets.size == 1 do
      throw <| IO.userError
        s!"{label} fallback has {matchingTargets.size} hidden targets for binding {bindingIndex}"
    unless matchingTargets[0]!.2 == expectedHref do
      throw <| IO.userError
        s!"{label} symbol '{fallbackLinks[index]!.2}' expected target '{expectedHref}', \
          got '{matchingTargets[0]!.2}'"
    unless fallbackLinks[index]!.1 == matchingTargets[0]!.2 do
      throw <| IO.userError
        s!"{label} fallback href '{fallbackLinks[index]!.1}' does not match hidden target '{matchingTargets[0]!.2}'"

private def inlineHrefForFirstPlaceholder (contents dataTex : String) : Option String := do
  let placeholderTail ← textAfter dataTex "\\href{#smm-eq-inline-"
  let placeholder ← textBefore placeholderTail "}"
  let bindingIndex ← (placeholder.splitOn "-").getLast?
  for rest in (contents.splitOn "<a class=\"smm-eq-target\"").drop 1 do
    let tag ← textBeforeTagEnd rest
    if attributeValue tag "data-k" == some bindingIndex then
      let href ← attributeValue tag "href"
      return href
  none

private def elementIds (html : String) : Array String := Id.run do
  let mut ids := #[]
  for element in (html.splitOn "<").drop 1 do
    let some tag := textBeforeTagEnd element
      | continue
    let firstChar := tag.toList.head?
    if firstChar == some '/' || firstChar == some '!' || firstChar == some '?' then
      continue
    for idAttribute in (tag.splitOn " id=\"").drop 1 do
      let some id := textBefore idAttribute "\""
        | continue
      ids := ids.push id
  return ids

private def checkApiHrefTarget
    (site sourcePage : System.FilePath) (href expectedAnchor : String) :
    IO (Except String Unit) := do
  let some targetPage := textBefore href "#"
    | return .error "API link has no target page"
  let some targetAnchor := textAfter href "#"
    | return .error "API link has no target fragment"
  unless targetAnchor == expectedAnchor do
    return .error s!"API target expected anchor '{expectedAnchor}', got '{targetAnchor}'"
  let targetPath := site / targetPage
  unless ← targetPath.pathExists do
    let sourceRelativePath := (sourcePage.parent.getD ".") / targetPage
    if sourceRelativePath != targetPath && (← sourceRelativePath.pathExists) then
      return .error
        s!"API target page '{targetPage}' exists relative to the source page, but not at the site root"
    return .error s!"API target page '{targetPage}' does not exist at the site root"
  let targetHtml ← IO.FS.readFile targetPath
  let matchingIds := elementIds targetHtml |>.filter (· == expectedAnchor)
  unless matchingIds.size == 1 do
    return .error
      s!"API target anchor '#{expectedAnchor}' does not resolve to exactly one element"
  return .ok ()

private def assertApiHrefTarget
    (site sourcePage : System.FilePath) (href expectedAnchor : String) : IO Unit := do
  match ← checkApiHrefTarget site sourcePage href expectedAnchor with
  | .ok _ => pure ()
  | .error message => throw <| IO.userError message

private def whereRows (html : String) : Array (String × String) := Id.run do
  let mut rows := #[]
  for whereList in (html.splitOn "<ul class=\"smm-eq-where\">").drop 1 do
    let some contents := textBefore whereList "</ul>"
      | continue
    for row in (contents.splitOn "<li").drop 1 do
      let some opening := textBeforeTagEnd row
        | continue
      let some rowId := textAfter opening "id=\""
        | continue
      let some rowId := textBefore rowId "\""
        | continue
      let some rowContents := textAfter row s!"{opening}>"
        | continue
      let some rowContents := textBefore rowContents "</li>"
        | continue
      rows := rows.push (rowId, rowContents)
  return rows

private def whereRowId (html key : String) : Except String String := do
  let rows := whereRows html |>.filter fun (_, contents) =>
    hasSubstring contents s!"<span class=\"smm-eq-symbol\">{key}</span>"
  if rows.isEmpty then throw s!"no where-list row lists symbol '{key}'"
  if rows.size > 1 then throw s!"more than one where-list row lists symbol '{key}'"
  let rowId := rows[0]!.1
  if (elementIds html |>.filter (· == rowId)).size != 1 then
    throw "duplicate where-list row id"
  pure rowId

private def targetHrefForPlaceholder (html placeholder : String) : Except String String := do
  let mut targetHrefs := #[]
  for equation in (html.splitOn "<div class=\"smm-eq\"").drop 1 do
    let some afterOpeningTag := textAfter equation ">"
      | continue
    let some contents := textBefore afterOpeningTag "</div>"
      | continue
    if !hasSubstring contents placeholder then continue
    for element in (contents.splitOn "<a").drop 1 do
      let some tag := textBeforeTagEnd element
        | continue
      let some className := attributeValue tag "class"
        | continue
      if className != "smm-eq-target" then continue
      let some equationId := attributeValue tag "data-eq"
        | continue
      let some bindingIndex := attributeValue tag "data-k"
        | continue
      if placeholder == s!"smm-eq-{equationId}-{bindingIndex}" then
        if let some href := attributeValue tag "href" then
          targetHrefs := targetHrefs.push href
  if targetHrefs.isEmpty then
    throw "no target for linked display equation symbol"
  if targetHrefs.size > 1 then
    throw "multiple targets for linked display equation symbol"
  pure targetHrefs[0]!

private def exactLinkedDimensionLine (dataTex spacing : String) : Option String :=
    Id.run do
  let markerPrefix := spacing ++ " {\\href{#"
  if !hasPrefix dataTex markerPrefix then return none
  let some rest := textAfter dataTex markerPrefix | return none
  let some target := textBefore rest "}{x}}=1" | return none
  if target.isEmpty || dataTex != markerPrefix ++ target ++ "}{x}}=1" then
    return none
  return some target

private def checkHrefForWhereRow
    (whereHtml href key expectedPagePath : String) : Except String (String × String) := do
  let rowId ← whereRowId whereHtml key
  let some actualPagePath := textBefore href "#"
    | throw s!"fragment mismatch: expected row id '{rowId}', got '<none>'"
  let some actualFragment := textAfter href "#"
    | throw s!"fragment mismatch: expected row id '{rowId}', got '<none>'"
  let targetIds := elementIds whereHtml |>.filter (· == actualFragment)
  if targetIds.isEmpty then
    throw s!"missing target id '#{actualFragment}' on rendered page"
  if targetIds.size > 1 then
    throw s!"target id '#{actualFragment}' is not unique on rendered page"
  unless actualPagePath == expectedPagePath do
    throw s!"page path mismatch: expected '{expectedPagePath}', got '{actualPagePath}'"
  unless actualFragment == rowId do
    throw s!"fragment mismatch: expected row id '{rowId}', got '{actualFragment}'"
  pure (rowId, href)

private def checkDimensionDataTex
    (html marker spacing expectedPagePath : String) : Except String Unit := do
  let dataTex := equationDataTexAfterMarker html marker
  let some target := dataTex.findSome? (fun value => exactLinkedDimensionLine value spacing)
    | throw s!"dimension equation data-tex does not contain exact linked line '{spacing} x=1'; got {String.intercalate " | " dataTex.toList}"
  let href ← targetHrefForPlaceholder html target
  let _ ← checkHrefForWhereRow html href "x" expectedPagePath
  pure ()

private def hrefForWhereRow
    (whereHtml linkHtml key expectedPagePath : String) : Except String (String × String) := do
  let some href := inlineHref linkHtml key
    | throw "no anchor inside the math span"
  checkHrefForWhereRow whereHtml href key expectedPagePath

private def expectError (result : Except String α) (expected : String) : IO Unit := do
  match result with
  | .error message =>
    unless message == expected do
      throw <| IO.userError s!"expected '{expected}', got '{message}'"
  | .ok _ =>
    throw <| IO.userError s!"expected '{expected}', but the check accepted the link"

private def hasNode : IO Bool := do
  try
    let result ← IO.Process.output { cmd := "node", args := #["--version"] }
    pure (result.exitCode == 0)
  catch _ =>
    pure false

private def lintGeneratedTex (inline : Bool) (source : String) : IO (Option String) := do
  let element := if inline then "inline math span" else "equation line"
  if inline then
    if let some failure ← Informal.MathLint.lint? { mode := .inline, source } then
      return some s!"generated {element} data-tex failed KaTeX lint: {failure.reason}\n{source}"
  else
    if let some failure ← Informal.MathLint.lint? { mode := .display, source } then
      return some s!"generated {element} data-tex failed KaTeX lint: {failure.reason}\n{source}"
  return none

private def lintRenderedMathHtml (html : String) : IO (Except String Nat) := do
  let mut count := 0
  for tex in spanDataTexValues html "<span class=\"smm-eq-line\"" do
    if tex.isEmpty then return .error "generated equation line is missing data-tex"
    if let some failure ← lintGeneratedTex false tex then return .error failure
    count := count + 1
  for tex in spanDataTexValues html "<span class=\"smm-m\"" do
    if tex.isEmpty then return .error "generated inline math span is missing data-tex"
    if let some failure ← lintGeneratedTex true tex then return .error failure
    count := count + 1
  return .ok count

private def lintRenderedSite (nodeAvailable : Bool) (site : System.FilePath) : IO Unit := do
  if !nodeAvailable then
    IO.println "SKIP generated equation and inline data-tex KaTeX lint (node unavailable)"
    return
  let mut count := 0
  for path in ← htmlFiles site do
    let html ← IO.FS.readFile path
    match ← lintRenderedMathHtml html with
    | .ok checked => count := count + checked
    | .error message => throw <| IO.userError s!"{path}: {message}"
  IO.println s!"PASS KaTeX lint on {count} generated equation lines and inline spans"

private def checkUnsupportedDimensionLint (nodeAvailable : Bool) : IO Unit := do
  if !nodeAvailable then
    IO.println "SKIP KaTeX unsupported-dimension checks (node unavailable)"
    return
  for tex in #[r##"\vspace{1em} x=1"##, r##"\mspace{2mu} x=1"##] do
    let failure? ← Informal.MathLint.lint? { mode := .display, source := tex }
    let some failure := failure?
      | throw <| IO.userError s!"KaTeX unexpectedly accepted '{tex}'"
    unless hasSubstring failure.reason "Undefined control sequence" do
      throw <| IO.userError
        s!"expected a KaTeX undefined-control-sequence error for '{tex}', got '{failure.reason}'"
    IO.println s!"PASS KaTeX rejects unsupported spacing in '{tex}'"

private def checkGeneratedLintSelfCheck (nodeAvailable : Bool) : IO Unit := do
  if !nodeAvailable then
    IO.println "SKIP generated data-tex broken-wrapper self-check (node unavailable)"
    return
  let brokenDataTex := r##"\href{#broken&amp;target}{x"##
  let brokenHtml :=
    "<span class=\"smm-eq-line\" data-tex=\"" ++ brokenDataTex ++ "\">x</span>"
  let extracted := spanDataTexValues brokenHtml "<span class=\"smm-eq-line\""
  unless extracted == #[r##"\href{#broken&target}{x"##] do
    throw <| IO.userError
      s!"generated data-tex extraction did not unescape the link wrapper: {extracted}"
  match ← lintRenderedMathHtml brokenHtml with
  | .error message =>
    unless message.startsWith "generated equation line data-tex failed KaTeX lint:" &&
        hasSubstring message r##"\href{#broken&target}{x"## do
      throw <| IO.userError s!"broken generated wrapper had the wrong lint diagnostic: {message}"
  | .ok _ =>
    throw <| IO.userError "expected a broken generated data-tex wrapper to fail KaTeX lint"
  IO.println "PASS generated data-tex wrapper lint self-check reports the distinct failure"

private structure LinkedEquationDomPayload where
  html : String
  dataTex : String
  removeTarget : Bool
  katexSource : String
deriving ToJson

private structure LinkedEquationDomResult where
  href : Option String
  linkCount : Nat
  fallbackLinkCount : Nat
deriving FromJson

private def linkedEquationDomWorker : String := r##"
const fs = require("node:fs");
const { JSDOM } = require("jsdom");
const payload = JSON.parse(fs.readFileSync(process.argv[1], "utf8"));
const dom = new JSDOM(payload.html, {
  runScripts: "outside-only",
  url: "https://fixture.test/Nested/index.html",
});
global.window = dom.window;
global.document = dom.window.document;
const katexModule = { exports: {} };
Function("module", "exports", payload.katexSource)(katexModule, katexModule.exports);
dom.window.katex = katexModule.exports.default ?? katexModule.exports;
if (!dom.window.katex || typeof dom.window.katex.render !== "function") {
  throw new Error("KaTeX renderer is unavailable");
}
const scripts = Array.from(dom.window.document.scripts).map(script => script.textContent);
const script = scripts.find(source =>
  source.includes('document.querySelectorAll(".smm-eq-line, .smm-eq-symbol, .smm-m")')
);
if (!script) throw new Error("linkedEquationJs was not found in the generated page");
const math = Array.from(dom.window.document.querySelectorAll(".smm-m[data-tex]"))
  .find(element => element.getAttribute("data-tex") === payload.dataTex);
if (!math) throw new Error("nested-math data-tex was not found in the generated page");
if (payload.removeTarget) {
  math.querySelectorAll(".smm-eq-target").forEach(target => target.remove());
}
dom.window.eval(script);
dom.window.document.dispatchEvent(new dom.window.Event("DOMContentLoaded"));
const links = Array.from(math.querySelectorAll("a[href]:not(.smm-eq-target)"));
const href = links.length === 1
  ? (() => {
      const target = new URL(links[0].getAttribute("href"), dom.window.document.URL);
      return target.pathname + target.hash;
    })()
  : null;
const fallbackLinkCount = dom.window.document.querySelectorAll(".smm-eq-fallback").length;
process.stdout.write(JSON.stringify({ href, linkCount: links.length, fallbackLinkCount }));
"##

private def hasJsdom : IO Bool := do
  try
    let result ← IO.Process.output {
      cmd := "node"
      args := #["--eval", "try { require.resolve('jsdom'); process.exit(0) } catch { process.exit(1) }"]
    }
    pure (result.exitCode == 0)
  catch _ =>
    pure false

private def assertNestedMathDomLink (result : LinkedEquationDomResult) :
    Except String Unit := do
  unless result.linkCount == 1 do
    throw s!"nested embedded-math render expected one linked symbol, got {result.linkCount}"
  unless result.href == some "/api/X.html#X" do
    throw "nested embedded-math link does not resolve to expected API target /api/X.html#X"

private def runLinkedEquationDom (html dataTex : String) (removeTarget : Bool) :
    IO (Except String LinkedEquationDomResult) := do
  let payload := {
    html
    dataTex
    removeTarget
    katexSource := Verso.Output.Html.katex.js
  : LinkedEquationDomPayload }
  let payloadJson := Json.compress <| toJson payload
  IO.FS.withTempDir fun temporary => do
    let payloadPath := temporary / "payload.json"
    IO.FS.writeFile payloadPath payloadJson
    let output ← IO.Process.output {
      cmd := "node"
      args := #["--eval", linkedEquationDomWorker, payloadPath.toString]
    }
    if output.exitCode != 0 then
      return .error s!"linkedEquationJs DOM execution failed: {output.stderr}"
    match Json.parse output.stdout with
    | .error message => return .error s!"linkedEquationJs DOM result was invalid JSON: {message}"
    | .ok json =>
      match fromJson? (α := LinkedEquationDomResult) json with
      | .ok result => return .ok result
      | .error message => return .error s!"linkedEquationJs DOM result had the wrong shape: {message}"

private def checkLinkedEquationDom (nodeAvailable : Bool) (page : System.FilePath)
    (dataTex : String) (fallbackPage : System.FilePath) (fallbackDataTex : String) :
    IO Unit := do
  if !nodeAvailable then
    IO.println "SKIP linkedEquationJs nested-math DOM check (node unavailable)"
    return
  if !(← hasJsdom) then
    if (← IO.getEnv "CI").isSome then
      throw <| IO.userError "CI requires jsdom for linkedEquationJs nested-math DOM check"
    IO.println "SKIP linkedEquationJs nested-math DOM check (jsdom unavailable)"
    return
  let html ← IO.FS.readFile page
  let rendered ← match ← runLinkedEquationDom html dataTex false with
    | .ok result => pure result
    | .error message => throw <| IO.userError message
  match assertNestedMathDomLink rendered with
  | .ok () => pure ()
  | .error message => throw <| IO.userError message
  let targetRemoved ← match ← runLinkedEquationDom html dataTex true with
    | .ok result => pure result
    | .error message => throw <| IO.userError message
  expectError (assertNestedMathDomLink targetRemoved)
    "nested embedded-math link does not resolve to expected API target /api/X.html#X"
  IO.println "PASS linkedEquationJs renders nested math and rewrites its API link"
  let fallbackHtml ← IO.FS.readFile fallbackPage
  let fallbackRendered ← match ← runLinkedEquationDom fallbackHtml fallbackDataTex false with
    | .ok result => pure result
    | .error message => throw <| IO.userError message
  unless fallbackRendered.fallbackLinkCount == 0 do
    throw <| IO.userError
      s!"KaTeX render left {fallbackRendered.fallbackLinkCount} no-JavaScript fallback links"
  IO.println "PASS KaTeX render replaces display and inline fallback links"

private def checkSelfDiagnostics : IO Unit := do
  IO.FS.withTempDir fun temporary => do
    let site := temporary / "site"
    let sourcePage := site / "Nested" / "index.html"
    IO.FS.createDirAll (sourcePage.parent.getD site)
    IO.FS.writeFile sourcePage "<html></html>"
    let absentPage ← checkApiHrefTarget site sourcePage "api/Absent.html#Absent" "Absent"
    expectError absentPage "API target page 'api/Absent.html' does not exist at the site root"
    let sourceRelativePage := (sourcePage.parent.getD site) / "api" / "X.html"
    IO.FS.createDirAll (sourceRelativePage.parent.getD site)
    IO.FS.writeFile sourceRelativePage "<html><body><div id=\"X\"></div></body></html>"
    let sourceRelative ← checkApiHrefTarget site sourcePage "api/X.html#X" "X"
    expectError sourceRelative
      "API target page 'api/X.html' exists relative to the source page, but not at the site root"
  IO.println "PASS API target self-check distinguishes absent and source-relative pages"

  let wrongRowHtml :=
    "<ul class=\"smm-eq-where\">" ++
    "<li id=\"eq-row-1\"><span class=\"smm-eq-symbol\">x</span> — target</li>" ++
    "<div id=\"eq-row-0\"></div>" ++
    "</ul><span class=\"smm-m\" data-tex=\"{\\href{#smm-eq-inline-0}{x}}\">" ++
    "x<a class=\"smm-eq-target\" href=\"#eq-row-0\"></a></span>"
  expectError (hrefForWhereRow wrongRowHtml wrongRowHtml "x" "")
    "fragment mismatch: expected row id 'eq-row-1', got 'eq-row-0'"
  IO.println "PASS wrong-row self-check reports exact fragment mismatch"
  let missingTargetHtml :=
    "<ul class=\"smm-eq-where\">" ++
    "<li id=\"eq-row-1\"><span class=\"smm-eq-symbol\">x</span> — target</li>" ++
    "</ul><span class=\"smm-m\" data-tex=\"x\">x</span>"
  expectError (hrefForWhereRow missingTargetHtml missingTargetHtml "x" "")
    "no anchor inside the math span"
  IO.println "PASS missing-target self-check reports exact diagnostic"
  let fallbackOnlySpacingHtml :=
    "<p>DIMENSION-SPACING-MARKER</p><span class=\"smm-eq-line\" data-tex=\"x=1\">" ++
    "\\hspace{1em} x=1</span>"
  expectError
    (checkDimensionDataTex fallbackOnlySpacingHtml "DIMENSION-SPACING-MARKER"
      r##"\hspace{1em}"## "")
    r##"dimension equation data-tex does not contain exact linked line '\hspace{1em} x=1'; got x=1"##
  IO.println "PASS spacing self-check rejects fallback-only TeX"
  let missingDimensionTargetHtml :=
    "<p>DIMENSION-SPACING-MARKER</p>" ++
    "<div class=\"smm-eq\" id=\"eq-eq\">" ++
    "<ul class=\"smm-eq-where\"><li id=\"eq-row-1\">" ++
    "<span class=\"smm-eq-symbol\">x</span> — target</li></ul>" ++
    "<span class=\"smm-eq-line\" data-tex=\"\\hspace{1em} {\\href{#smm-eq-eq-0}{x}}=1\">" ++
    "\\hspace{1em} x=1</span>" ++
    "<a class=\"smm-eq-target\" data-eq=\"eq\" data-k=\"0\" href=\"#missing\" hidden=\"hidden\"></a>" ++
    "</div>"
  expectError
    (checkDimensionDataTex missingDimensionTargetHtml "DIMENSION-SPACING-MARKER"
      r##"\hspace{1em}"## "")
    "missing target id '#missing' on rendered page"
  IO.println "PASS dimension-link self-check reports missing target"
  let outsideEquationTargetHtml :=
    "<div class=\"smm-eq\" id=\"eq-eq\">" ++
    "<span class=\"smm-eq-line\" data-tex=\"{\\href{#smm-eq-eq-0}{x}}=1\">x=1</span>" ++
    "</div>" ++
    "<a class=\"smm-eq-target\" data-eq=\"eq\" data-k=\"0\" href=\"#eq-row-1\" hidden=\"hidden\"></a>"
  expectError (targetHrefForPlaceholder outsideEquationTargetHtml "smm-eq-eq-0")
    "no target for linked display equation symbol"
  IO.println "PASS equation target self-check ignores anchors after the equation boundary"
  expectError
    (assertNestedMathDomLink {
      href := some "/Nested/index.html#smm-eq-inline-0"
      linkCount := 1
      fallbackLinkCount := 0
    })
    "nested embedded-math link does not resolve to expected API target /api/X.html#X"
  IO.println "PASS missing nested-math API target fails its DOM-link assertion distinctly"

private def assertFixture (nodeAvailable : Bool) (site : System.FilePath)
    (messages : Array LogMessage) : IO Unit := do
  let errors := messages.filterMap fun message =>
    match message.severity with
    | .error => some message.text
    | .warning => none
  unless errors.isEmpty do
    throw <| IO.userError s!"render fixture has errors: {String.intercalate "\n" errors.toList}"

  let displaySource := "x + y = 1"
  let inlineSource := "x + y"
  let (fallbackPage, fallbackHtml) ← pageWithMarker site "FALLBACK-DISPLAY-MARKER"
  let (fallbackInlinePage, _) ← pageWithMarker site "FALLBACK-INLINE-MARKER"
  unless fallbackPage == fallbackInlinePage do
    throw <| IO.userError "display and inline fallback fixture rendered on different pages"
  let some (displayTag, displayContents) :=
      spanWithClassAndSource fallbackHtml "smm-eq-line" displaySource
    | throw <| IO.userError "fallback display line was not rendered"
  let some displayEquation :=
      equationContainerAfterMarker fallbackHtml "FALLBACK-DISPLAY-MARKER"
    | throw <| IO.userError "fallback display equation container was not rendered"
  assertFallbackLinks "display" displaySource displayTag displayContents displayEquation
    #["x", "y"] #["api/X.html#X", "api/K.html#K"]
  let some (inlineTag, inlineContents) :=
      spanWithClassAndSource fallbackHtml "smm-m" inlineSource
    | throw <| IO.userError "fallback inline math span was not rendered"
  assertFallbackLinks "inline" inlineSource inlineTag inlineContents inlineContents
    #["x", "y"] #["api/X.html#X", "api/K.html#K"]
  let some fallbackDataTex := attributeValue inlineTag "data-tex"
    | throw <| IO.userError "fallback inline math is missing data-tex"
  IO.println "PASS display and inline fallback anchors match their hidden API targets"

  let (childPage, childHtml) ← pageWithMarker site "CHILD-MATH-MARKER"
  let some inheritedHref := inlineHref childHtml "p"
    | throw <| IO.userError "inherited parent binding has no anchor inside child math"
  unless inheritedHref == "api/X.html#X" do
    throw <| IO.userError s!"inherited API binding expected 'api/X.html#X', got '{inheritedHref}'"
  assertApiHrefTarget site childPage inheritedHref "X"
  IO.println "PASS parent-section API binding resolves to unique api/X.html#X anchor"

  let (apiPage, apiHtml) ← pageWithMarker site "API-MATH-MARKER"
  let some apiHref := inlineHref apiHtml "q"
    | throw <| IO.userError "API symbol has no anchor inside the math span"
  unless apiHref == "api/X.html#X" do
    throw <| IO.userError s!"API target expected 'api/X.html#X', got '{apiHref}'"
  assertApiHrefTarget site apiPage apiHref "X"
  IO.println "PASS API resolver URL and target anchor are exact"

  let (kindPage, kindHtml) ← pageWithMarker site "KIND-MATH-MARKER"
  let some kindHref := inlineHref kindHtml "r"
    | throw <| IO.userError "kind symbol has no anchor inside the math span"
  unless kindHref == "api/K.html#K" do
    throw <| IO.userError s!"kind target expected 'api/K.html#K', got '{kindHref}'"
  assertApiHrefTarget site kindPage kindHref "K"
  IO.println "PASS kind resolver URL and target anchor are exact"

  let (wrappedAtomPage, wrappedAtomHtml) ← pageWithMarker site "WRAPPED-MATH-ATOM-MARKER"
  let some (wrappedAtomDataTex, wrappedAtomContents) :=
      inlineSpanWithDataTexPrefix wrappedAtomHtml r##"\mathop{"##
    | throw <| IO.userError "wrapped math atom has no linked data-tex span"
  let some wrappedAtomHref :=
      inlineHrefForFirstPlaceholder wrappedAtomContents wrappedAtomDataTex
    | throw <| IO.userError "wrapped math atom has no anchor inside its math span"
  unless wrappedAtomHref == "api/X.html#X" do
    throw <| IO.userError
      s!"wrapped math atom expected 'api/X.html#X', got '{wrappedAtomHref}'"
  assertApiHrefTarget site wrappedAtomPage wrappedAtomHref "X"
  IO.println "PASS braced math-atom wrapper links its original symbol"

  let (wrappedIndexedPage, wrappedIndexedHtml) ←
    pageWithMarker site "WRAPPED-INDEXED-MATH-ATOM-MARKER"
  let some (wrappedIndexedDataTex, wrappedIndexedContents) :=
      inlineSpanWithDataTexPrefix wrappedIndexedHtml r##"{\href{#smm-eq-inline-"##
    | throw <| IO.userError "wrapped indexed math atom has no linked data-tex span"
  let some wrappedIndexedSuffix := textAfter wrappedIndexedDataTex r##"\mathop{f}"##
    | throw <| IO.userError "wrapped indexed data-tex has no \\mathop{f} base"
  unless wrappedIndexedSuffix.startsWith "_i" do
    throw <| IO.userError
      s!"wrapped indexed data-tex expected the subscript outside the operator, got '{wrappedIndexedDataTex}'"
  let some wrappedIndexedHref :=
      inlineHrefForFirstPlaceholder wrappedIndexedContents wrappedIndexedDataTex
    | throw <| IO.userError "wrapped indexed math atom has no anchor inside its math span"
  unless wrappedIndexedHref == "api/X.html#X" do
    throw <| IO.userError
      s!"wrapped indexed math atom expected 'api/X.html#X', got '{wrappedIndexedHref}'"
  assertApiHrefTarget site wrappedIndexedPage wrappedIndexedHref "X"
  IO.println "PASS indexed math-atom wrapper keeps its subscript outside the operator"

  let operatorSource := r##"\operatorname{arg\,min}"##
  let (operatorPage, operatorDataTex, operatorContents) ←
    inlineSpanWithTexPrefixOnSite site operatorSource ""
  let some operatorHref :=
      inlineHrefForFirstPlaceholder operatorContents operatorDataTex
    | throw <| IO.userError "bound operator has no anchor inside the math span"
  unless operatorHref == "api/X.html#X" do
    throw <| IO.userError
      s!"operator target expected 'api/X.html#X', got '{operatorHref}'"
  assertApiHrefTarget site operatorPage operatorHref "X"
  IO.println "PASS bound operator symbol links to the exact API target"

  let embeddedMathPrefix := r##"\textbf{for \("##
  let (embeddedMathPage, embeddedMathDataTex, embeddedMathContents) ←
    inlineSpanWithDataTexPrefixOnSite site embeddedMathPrefix
  let some embeddedMathHref :=
      inlineHrefForFirstPlaceholder embeddedMathContents embeddedMathDataTex
    | throw <| IO.userError "embedded text-group math has no anchor inside the math span"
  unless embeddedMathHref == "api/X.html#X" do
    throw <| IO.userError
      s!"embedded text-group math expected 'api/X.html#X', got '{embeddedMathHref}'"
  assertApiHrefTarget site embeddedMathPage embeddedMathHref "X"
  IO.println "PASS embedded font-group math links t to the exact API target"

  let recursiveMathPrefix := r##"\text{when \textbf{$"##
  let (recursiveMathPage, recursiveMathDataTex, recursiveMathContents) ←
    inlineSpanWithDataTexPrefixOnSite site recursiveMathPrefix
  let recursiveMathLinks :=
    (recursiveMathContents.splitOn "<a class=\"smm-eq-target\"").length - 1
  unless recursiveMathLinks == 1 do
    throw <| IO.userError
      s!"nested embedded math expected exactly one symbol link, got {recursiveMathLinks}"
  let some recursiveMathHref :=
      inlineHrefForFirstPlaceholder recursiveMathContents recursiveMathDataTex
    | throw <| IO.userError "nested embedded text-group math has no anchor"
  unless recursiveMathHref == "api/X.html#X" do
    throw <| IO.userError
      s!"nested embedded math expected 'api/X.html#X', got '{recursiveMathHref}'"
  assertApiHrefTarget site recursiveMathPage recursiveMathHref "X"
  IO.println "PASS nested text-group math renders exactly one t link"
  checkLinkedEquationDom nodeAvailable recursiveMathPage recursiveMathDataTex
    fallbackPage fallbackDataTex

  let limitedSource := r##"\operatorname{arg\,min}\limits_{x} f"##
  let (limitedPage, limitedDataTex, limitedContents) ←
    inlineSpanWithTexPrefixOnSite site limitedSource "\\mathop{"
  unless hasSubstring limitedDataTex "}}}}\\limits_" do
    throw <| IO.userError
      "bound limited operator does not keep limits attached to its linked mathop atom"
  let some limitedHref := inlineHrefForFirstPlaceholder limitedContents limitedDataTex
    | throw <| IO.userError "limited bound operator has no anchor inside the math span"
  unless limitedHref == "api/X.html#X" do
    throw <| IO.userError
      s!"limited operator target expected 'api/X.html#X', got '{limitedHref}' in data-tex '{limitedDataTex}'"
  assertApiHrefTarget site limitedPage limitedHref "X"

  let unboundSource := r##"\operatorname{arg\,min}\limits_{x} g"##
  let (_, unboundLimitedDataTex, _) ←
    inlineSpanWithTexPrefixOnSite site unboundSource r##"\operatorname{arg\,min}"##
  let some unboundOperator := textBefore unboundLimitedDataTex "\\limits"
    | throw <| IO.userError "unbound limited operator lost its limits modifier"
  unless unboundOperator == r##"\operatorname{arg\,min}"## do
    throw <| IO.userError
      s!"unbound limited operator was rewritten: '{unboundOperator}'"
  IO.println "PASS unbound limited operator keeps its original spelling"

  let (forwardPage, forwardHtml) ← pageWithMarker site "FORWARD-MATH-MARKER"
  let (targetPage, targetHtml) ← pageWithMarker site "FUTURE-EQUATION-TARGET-MARKER"
  unless targetPage != forwardPage do
    throw <| IO.userError "forward equation and reference rendered on the same page"
  let (rowId, href) ← match hrefForWhereRow targetHtml forwardHtml "x" "Future-equation/" with
    | .ok result => pure result
    | .error message => throw <| IO.userError s!"forward equation href failed: {message}"
  unless hasSubstring targetHtml s!"<li id=\"{rowId}\"" do
    throw <| IO.userError s!"forward target page has no where-list row id '{rowId}'"
  unless href == s!"Future-equation/#{rowId}" do
    throw <| IO.userError s!"forward equation expected href 'Future-equation/#{rowId}', got '{href}'"
  IO.println s!"PASS forward eq reference targets unique where-list row {href}"

  let (_, dimensionHtml) ← pageWithMarker site "DIMENSION-SPACING-MARKER"
  let dataTex := equationDataTexAfterMarker dimensionHtml "DIMENSION-SPACING-MARKER"
  unless dataTex.size == 4 do
    throw <| IO.userError s!"expected 4 equation data-tex lines, got {dataTex.size}"
  for tex in #[r##"\hspace{1em}"##, r##"\kern1em"##, r##"\mkern2mu"##, r##"\hskip1em"##] do
    match checkDimensionDataTex dimensionHtml "DIMENSION-SPACING-MARKER" tex "Dimension-spacing/" with
    | .ok _ => pure ()
    | .error message => throw <| IO.userError message
  IO.println "PASS supported dimension spacing links to the unique x definition row"
  lintRenderedSite nodeAvailable site

def main : IO Unit := do
  checkSelfDiagnostics
  let nodeAvailable ← hasNode
  if !nodeAvailable && (← IO.getEnv "CI").isSome then
    throw <| IO.userError "CI requires Node.js for KaTeX and linked-equation render checks"
  checkUnsupportedDimensionLint nodeAvailable
  checkGeneratedLintSelfCheck nodeAvailable
  renderMultiDocument linkedEquationRenderFixture.toPart (assertFixture nodeAvailable)
