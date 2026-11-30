/-
# Workflow — modules and the data records they read and write, as a diagram

A deployed model is a set of modules, each with an input and an output `IngestContract`,
allocated to pipelines that run on their own schedules. `IngestCard` renders one stage's
contracts; this module derives what couples them: which module reads which planes of which
record, which records a pipeline takes from another pipeline, and which come from outside.

The input is a `Spec`: the modules in execution order, the reads no contract shows
(`Lookup`), and the pipelines. `Spec.graph` derives the module and data-record graph, or
names what is inconsistent; `Graph.layout` places it as stacked lanes that share their
columns; `Layout.svg` draws it as a neutral `Svg` tree with a link on every module and plane
the caller has a target for.

Nothing here depends on a document framework. `Svg.render` gives markup to embed in a page,
`Svg.document` a standalone file, and `styleSheet` the rules for the classes used; a client
with its own markup type maps the `Svg` tree's two constructors instead.
-/

module

public import PropertyKindCalculus.CertifiedIngest

@[expose] public section Interface

namespace PropertyKindCalculus.Workflow

open Lean (ToJson FromJson)
open PropertyKindCalculus

/-! ## Identities -/

/-- Which of a module's two contracts a plane belongs to. -/
inductive ContractSide where
  /-- The planes the module reads. -/
  | input
  /-- The planes the module writes. -/
  | output
deriving Repr, Inhabited, BEq, DecidableEq, ToJson, FromJson

/-- The word a side contributes to a row's key and anchor. -/
def ContractSide.word : ContractSide → String
  | .input => "in"
  | .output => "out"

/-- A module's identifier. -/
structure ModuleId where
  /-- The identifier string. -/
  id : String
deriving Repr, Inhabited, BEq, ToJson, FromJson

/-- The name of a plane in a contract. -/
structure PlaneName where
  /-- The name string. -/
  name : String
deriving Repr, Inhabited, BEq, ToJson, FromJson

/-- One plane of one of a module's contracts. -/
structure PlaneRow where
  /-- The module. -/
  module : ModuleId
  /-- The contract the plane is declared in. -/
  side : ContractSide
  /-- The plane. -/
  plane : PlaneName
deriving Repr, Inhabited, BEq, ToJson, FromJson

/-- The row's key in the traversal domain, and the stem of its anchor. -/
def PlaneRow.key (r : PlaneRow) : String :=
  s!"{r.module.id}-{r.side.word}-{r.plane.name}"

/-- A short text drawn in the diagram. -/
structure Label where
  /-- The text. -/
  text : String
deriving Repr, Inhabited, BEq

/-- The name of an external product a workflow is given. -/
structure ProductName where
  /-- The name string. -/
  name : String
deriving Repr, Inhabited, BEq

/-- A link target. -/
structure Href where
  /-- The URL. -/
  url : String
deriving Repr, Inhabited, BEq

/-! ## The specification a client supplies -/

/-- One module: a computational element with an input and an output contract. -/
structure ModuleSpec where
  /-- The module's identifier. -/
  id : ModuleId
  /-- The label under the identifier. -/
  label : Label
  /-- The external product the module ingests, when it ingests one. -/
  product : Option ProductName
  /-- The planes the module reads. -/
  input : Option IngestContract
  /-- The planes the module writes. -/
  output : IngestContract
deriving Repr, Inhabited, BEq

/-- A read the contracts do not show: `reader` consults planes of `producer`'s record that
are not planes of its own input contract. -/
structure Lookup where
  /-- The module that reads. -/
  reader : ModuleId
  /-- The module whose record is read. -/
  producer : ModuleId
  /-- The planes read. -/
  planes : List PlaneName
deriving Repr, Inhabited, BEq

/-- Where an input plane is read from, when the default is not it: `producerOf` takes the
latest earlier writer, which is wrong when an earlier one of the same kind is meant. -/
structure Binding where
  /-- The module that reads. -/
  reader : ModuleId
  /-- The plane of its input contract. -/
  plane : PlaneName
  /-- The earlier module whose record it is read from. -/
  producer : ModuleId
  /-- The plane of that record, of the same kind. -/
  source : PlaneName
deriving Repr, Inhabited, BEq

/-- One pipeline: the modules allocated to it, drawn as one lane. Allocation is the only
thing declared: a record a member reads that a non-member writes is a dependency on the
pipeline that runs its writer, derived from the reads. -/
structure Pipeline where
  /-- The lane's title. -/
  title : Label
  /-- How often the pipeline runs. -/
  cadence : Label
  /-- The modules it runs. -/
  members : List ModuleId
deriving Repr, Inhabited, BEq

/-- Everything the diagram is derived from. -/
structure Spec where
  /-- The modules, in execution order. -/
  modules : List ModuleSpec
  /-- The declared reads. -/
  lookups : List Lookup
  /-- The pipelines, in the order their lanes are stacked. -/
  pipelines : List Pipeline
  /-- The input planes read from elsewhere than the default. -/
  bindings : List Binding := []
deriving Repr, Inhabited, BEq

/-! ## The derived graph -/

/-- A data record: the output of a module, or an external product given to the workflow. -/
inductive RecordId where
  /-- The record a module writes: its output contract. -/
  | produced (module : ModuleId)
  /-- An ancillary record: an external product. -/
  | ancillary (product : ProductName)
deriving Repr, Inhabited, BEq

/-- A data record and the planes it carries. -/
structure DataRecord where
  /-- Which record. -/
  id : RecordId
  /-- Its planes, each named by the contract that declares it. -/
  planes : List PlaneRow
deriving Repr, Inhabited, BEq

/-- Why a read is in the graph. -/
inductive ReadBasis where
  /-- An input plane bound to a record through the contracts. -/
  | bound
  /-- A `Lookup` the specification declares. -/
  | declared
deriving Repr, Inhabited, BEq

/-- A module reading planes of a record. -/
structure Read where
  /-- The record read. -/
  record : RecordId
  /-- The module that reads. -/
  reader : ModuleId
  /-- The planes read, by the record's names. -/
  planes : List PlaneName
  /-- Why the read is there. -/
  basis : ReadBasis
deriving Repr, Inhabited, BEq

/-- The module and data-record graph: every module writes its own record, and reads these. -/
structure Graph where
  /-- The modules. -/
  modules : List ModuleSpec
  /-- The records. -/
  records : List DataRecord
  /-- The reads. -/
  reads : List Read
deriving Repr, Inhabited, BEq

/-- Groups values by key, keys in order of first appearance. -/
def collect {κ α : Type} [BEq κ] (pairs : List (κ × α)) : List (κ × List α) :=
  pairs.foldl (fun acc (k, a) =>
    if acc.any (·.1 == k) then
      acc.map fun (k', as) => if k' == k then (k', as ++ [a]) else (k', as)
    else acc ++ [(k, [a])]) []

/-- The candidate source of an input slot: the latest earlier writer of a plane of its name and
kind, else of its (non-nominal) kind. `Spec.graph` refuses a candidate that is not the only one. -/
def producerOf (earlier : List ModuleSpec) (s : IngestSlot) : Option (ModuleId × PlaneName) :=
  let latest (p : IngestSlot → Bool) : Option (ModuleId × PlaneName) :=
    earlier.reverse.findSome? fun m => (m.output.slots.find? p).map fun o => (m.id, ⟨o.name⟩)
  (latest fun o => o.name == s.name && o.kindId == s.kindId) <|>
    (if s.kindId == (IngestContract.nominalSlot "" "").kindId then none
     else latest fun o => o.kindId == s.kindId)

/-- Derives the graph. An input plane read from no earlier module belongs to the module's
external product. A specification that names a module or plane that is not there, or leaves
such a plane without a product or a read record without a pipeline, is an error. -/
def Spec.graph (s : Spec) : Except String Graph := do
  let mut reads : List Read := []
  let mut given : List (ProductName × PlaneRow) := []
  for b in s.bindings do
    unless s.modules.any fun m =>
        m.id == b.reader && ((m.input.map (·.names)).getD []).contains b.plane.name do
      throw s!"binding: {b.reader.id} has no input plane {b.plane.name}"
    unless (s.bindings.filter fun c => c.reader == b.reader && c.plane == b.plane).length == 1 do
      throw s!"binding: {b.reader.id}.{b.plane.name} is bound more than once"
  for (m, i) in s.modules.zipIdx do
    let earlier := s.modules.take i
    let mut sources : List (Option (ModuleId × PlaneName) × PlaneName) := []
    for sl in (m.input.map (·.slots)).getD [] do
      match s.bindings.find? fun b => b.reader == m.id && b.plane.name == sl.name with
      | none =>
        let found := producerOf earlier sl
        if let some (p, n) := found then
          let same := ((earlier.find? (·.id == p)).map (·.output.slots)).getD [] |>.filter
            (·.kindId == sl.kindId)
          unless n.name == sl.name || same.length == 1 do
            throw s!"module {m.id.id} reads {sl.name}, which matches {same.map (·.name)} of \
              {p.id} by kind alone, and no binding says which"
          -- A later writer of the kind under another name could be the one meant.
          let later := ((earlier.dropWhile (·.id != p)).drop 1).filter fun w =>
            sl.kindId != (IngestContract.nominalSlot "" "").kindId &&
              w.output.slots.any (·.kindId == sl.kindId)
          unless n.name != sl.name || later.isEmpty do
            throw s!"module {m.id.id} reads {sl.name}, which {p.id} writes, but the later \
              {later.map (·.id.id)} write its kind too, and no binding says which"
        sources := sources ++ [(found, ⟨sl.name⟩)]
      | some b =>
        let some producer := earlier.find? (·.id == b.producer)
          | throw s!"binding of {m.id.id}.{sl.name}: no earlier module {b.producer.id}"
        unless producer.output.slots.any fun o =>
            o.name == b.source.name && o.kindId == sl.kindId do
          throw s!"binding of {m.id.id}.{sl.name}: {b.producer.id} writes no plane \
            {b.source.name} of its kind"
        sources := sources ++ [(some (b.producer, b.source), ⟨sl.name⟩)]
    let bound := collect (sources.filterMap (·.1))
    reads := reads ++ bound.map fun (p, ns) => ⟨.produced p, m.id, ns, .bound⟩
    let loose := sources.filterMap fun (p, n) => if p.isNone then some n else none
    unless loose.isEmpty do
      let some product := m.product
        | throw s!"module {m.id.id} reads {loose.map (·.name)}, which no earlier module \
            writes, and names no external product"
      reads := reads ++ [⟨.ancillary product, m.id, loose, .bound⟩]
      given := given ++ loose.map fun n => (product, ⟨m.id, .input, n⟩)
  for l in s.lookups do
    unless s.modules.any (·.id == l.reader) do
      throw s!"lookup of {l.producer.id}: no module {l.reader.id}"
    let some producer := s.modules.find? (·.id == l.producer)
      | throw s!"lookup by {l.reader.id}: no module {l.producer.id}"
    unless l.planes.all fun n => producer.output.names.contains n.name do
      throw s!"lookup by {l.reader.id}: {l.producer.id} does not write {l.planes.map (·.name)}"
    reads := reads ++ [⟨.produced l.producer, l.reader, l.planes, .declared⟩]
  for p in s.pipelines do
    for id in p.members do
      unless s.modules.any (·.id == id) do
        throw s!"pipeline {p.title.text}: no module {id.id}"
    for r in reads do
      if let .produced m := r.record then
        unless !p.members.contains r.reader || s.pipelines.any (·.members.contains m) do
          throw s!"pipeline {p.title.text}: {r.reader.id} reads the record of {m.id}, \
            which no pipeline runs"
  let produced := s.modules.map fun m =>
    (⟨.produced m.id, m.output.names.map fun n => ⟨m.id, .output, ⟨n⟩⟩⟩ : DataRecord)
  let ancillary := (collect given).map fun (p, rows) => (⟨.ancillary p, rows⟩ : DataRecord)
  return { modules := s.modules, records := ancillary ++ produced, reads }

/-! ## Layout -/

/-- A node of the drawn graph. -/
inductive NodeId where
  /-- A module. -/
  | module (id : ModuleId)
  /-- A data record. -/
  | record (id : RecordId)
  /-- Where an arrow between a record and a module crosses a column between them. -/
  | waypoint (record : RecordId) (module : ModuleId) (column : Nat)
deriving Repr, Inhabited, BEq

/-- A drawn arrow: a module writing its record, or a record being read. -/
structure Edge where
  /-- Where the arrow starts. -/
  source : NodeId
  /-- Where it ends. -/
  target : NodeId
  /-- A write is `bound`; a read carries its own basis. -/
  basis : ReadBasis
  /-- The waypoints the arrow passes through, source side first. -/
  via : List NodeId
deriving Repr, Inhabited, BEq

/-- A rectangle in SVG user units. -/
structure Box where
  /-- Left edge. -/
  x : Nat
  /-- Top edge. -/
  y : Nat
  /-- Width. -/
  w : Nat
  /-- Height. -/
  h : Nat
deriving Repr, Inhabited, BEq

/-- The vertical center of a box. -/
def Box.cy (b : Box) : Nat := b.y + b.h / 2

/-- The horizontal center of a box. -/
def Box.cx (b : Box) : Nat := b.x + b.w / 2

/-- A node and where it is drawn. -/
structure Placed where
  /-- The node. -/
  node : NodeId
  /-- Its column, from the left. -/
  column : Nat
  /-- Its rectangle. -/
  box : Box
deriving Repr, Inhabited, BEq

/-- One pipeline's lane, laid out. -/
structure Lane where
  /-- The pipeline. -/
  pipeline : Pipeline
  /-- The lane's frame. -/
  frame : Box
  /-- Its nodes. -/
  nodes : List Placed
  /-- Its arrows. -/
  edges : List Edge
deriving Repr, Inhabited, BEq

/-- A record drawn in two lanes: the lane that writes it and a lane below that reads it. -/
structure SameRecord where
  /-- The record. -/
  record : RecordId
  /-- Its rectangle in the lane that writes it. -/
  original : Box
  /-- Its rectangle in the lane that reads it. -/
  copy : Box
  /-- Where the line between the two runs down. -/
  x : Nat
deriving Repr, Inhabited, BEq

/-- The whole diagram, laid out. -/
structure Layout where
  /-- The graph drawn. -/
  graph : Graph
  /-- The lanes, top to bottom. -/
  lanes : List Lane
  /-- The lines joining a record to its copy in a lane below. -/
  same : List SameRecord
  /-- Total width. -/
  width : Nat
  /-- Total height. -/
  height : Nat
deriving Repr, Inhabited, BEq

def moduleW : Nat := 96
def moduleH : Nat := 40
def recordW : Nat := 172
def colGap : Nat := 36
/-- The spacing of the `SameRecord` lines that share a gap. -/
def sameGap : Nat := 6
def rowGap : Nat := 12
def margin : Nat := 22
def laneHeader : Nat := 46
def laneGap : Nat := 16
def legendH : Nat := 34
/-- The width the legend needs, so a narrow diagram is not cut short of it. -/
def legendW : Nat := 1150
/-- How many characters of plane names fit on one line of a record. -/
def lineBudget : Nat := 22

/-- A record's planes broken into the lines it is drawn with. -/
def planeLines (planes : List PlaneRow) : List (List PlaneRow) :=
  planes.foldl (fun lines r =>
    match lines.getLast? with
    | some last =>
      if (last.map (·.plane.name.length + 2)).sum + r.plane.name.length ≤ lineBudget then
        lines.dropLast ++ [last ++ [r]]
      else lines ++ [[r]]
    | none => [[r]]) []

/-- The planes of a record. -/
def Graph.planesOf (g : Graph) (id : RecordId) : List PlaneRow :=
  ((g.records.find? (·.id == id)).map (·.planes)).getD []

/-- The pipeline that runs the module writing a record, when that is not `p`: the record is
then one `p` reads but does not produce. -/
def Pipeline.origin (ps : List Pipeline) (p : Pipeline) : RecordId → Option Pipeline
  | .produced m => if p.members.contains m then none else ps.find? (·.members.contains m)
  | .ancillary _ => none

/-- The planes a record shows in a pipeline's lane: all of them where it is written or
ancillary, and only those the pipeline's modules read where another pipeline writes it. -/
def Graph.planesIn (g : Graph) (p : Pipeline) (id : RecordId) : List PlaneRow :=
  let written := match id with | .produced m => p.members.contains m | .ancillary _ => true
  (g.planesOf id).filter fun row => written || g.reads.any fun r =>
    r.record == id && p.members.contains r.reader && r.planes.contains row.plane

/-- The width and height a node is drawn with: a record has a title line above its planes,
and a waypoint only keeps a row free for the arrow through it. -/
def Graph.sizeOf (g : Graph) (p : Pipeline) : NodeId → Nat × Nat
  | .module _ => (moduleW, moduleH)
  | .record id => (recordW, 12 + 14 * ((planeLines (g.planesIn p id)).length + 1))
  | .waypoint .. => (0, 6)

/-- A node's place in the execution order, the tie-break inside a column. Waypoints come
last, so a passing arrow runs below the nodes of the column it crosses. -/
def Graph.rank (g : Graph) : NodeId → Nat
  | .module id => 2 * g.modules.findIdx (·.id == id)
  | .record r => record r
  | .waypoint r _ _ => 2 * g.modules.length + record r
where
  record : RecordId → Nat
    | .produced id => 2 * g.modules.findIdx (·.id == id) + 1
    | .ancillary p =>
    2 * g.modules.findIdx fun m =>
      g.reads.any fun r => r.record == .ancillary p && r.reader == m.id


/-- The nodes and arrows of one pipeline: the modules allocated to it, the records they
write, and every record they read, whether ancillary or written in another pipeline. -/
def Graph.lane (g : Graph) (p : Pipeline) : List NodeId × List Edge :=
  let member (id : ModuleId) := p.members.contains id
  let reads := g.reads.filter (member ·.reader)
  let shown (id : RecordId) : Bool :=
    (match id with | .produced m => member m | .ancillary _ => false) ||
      reads.any (·.record == id)
  let mods := g.modules.filter (member ·.id)
  (mods.map (.module ·.id) ++ (g.records.filter (shown ·.id)).map (.record ·.id),
   mods.map (fun m => ⟨.module m.id, .record (.produced m.id), .bound, []⟩) ++
    reads.map fun r =>
      ⟨.record r.record, .module r.reader, r.basis, []⟩)

/-- The column a node takes counting from the left: its pin if it has one, else one more
than the furthest node that feeds it. -/
def level (edges : List Edge) (pin : NodeId → Option Nat) : Nat → NodeId → Nat
  | 0, n => (pin n).getD 0
  | fuel + 1, n =>
    match pin n with
    | some c => c
    | none =>
      -- Each feeding node once, however many arrows come from it.
      (((edges.filter (·.target == n)).map (·.source)).eraseDups.map fun s =>
        level edges pin fuel s + 1).foldl max 0

/-- A node's column: its level, moved right until it is next to the nearest node it feeds.
A pinned node and a node that feeds nothing stay at their level. -/
def column (edges : List Edge) (pin : NodeId → Option Nat) (size : Nat) : Nat → NodeId → Nat
  | 0, n => level edges pin size n
  | fuel + 1, n =>
    match pin n, ((edges.filter (·.source == n)).map (·.target)).eraseDups.map fun t =>
        column edges pin size fuel t with
    | some c, _ => c
    | none, [] => level edges pin size n
    | none, c :: cs => cs.foldl min c - 1

/-- An arrow with a waypoint in each column between its ends. -/
def Edge.routed (col : NodeId → Nat) (e : Edge) : Edge :=
  let between := (List.range (col e.target - col e.source - 1)).map (col e.source + 1 + ·)
  match e.source, e.target with
  | .record r, .module m | .module m, .record r =>
    { e with via := between.map (.waypoint r m ·) }
  | _, _ => e

/-- The nodes an arrow passes, in order, as consecutive pairs. -/
def Edge.hops (e : Edge) : List (NodeId × NodeId) :=
  let path := [e.source] ++ e.via ++ [e.target]
  path.zip (path.drop 1)

/-- A lane's columns, left to right. Inside a column the nodes are ordered by the mean
position of what they feed and then by execution order, which keeps arrows from crossing
where the graph allows it. -/
def Graph.stacks (g : Graph) (nodes : List (NodeId × Nat)) (hops : List (NodeId × NodeId))
    (count : Nat) : List (List NodeId) :=
  let step (acc : List (List NodeId) × List (NodeId × Float)) (c : Nat) :=
    let key (n : NodeId) : Float :=
      let fed := (hops.filter (·.1 == n)).filterMap fun h => acc.2.lookup h.2
      if fed.isEmpty then 0.5 else fed.foldl (· + ·) 0.0 / fed.length.toFloat
    let stack := (((nodes.filter (·.2 == c)).map fun (n, _) => (key n, g.rank n, n)).mergeSort
      fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)).map (·.2.2)
    (stack :: acc.1, acc.2 ++ stack.zipIdx.map fun (n, i) =>
      (n, (i.toFloat + 0.5) / stack.length.toFloat))
  ((List.range count).reverse.foldl step ([], [])).1

/-- Lays the pipelines out as stacked lanes that share their columns. A record a pipeline
reads from a pipeline above is drawn in its own lane too, in the column of the original,
and the two are joined by a `SameRecord` line in the gap left of that column. -/
def Graph.layout (g : Graph) (pipelines : List Pipeline) : Layout :=
  let parts := pipelines.foldl (fun (acc : List (Pipeline × List Edge × List (NodeId × Nat))) p =>
    let (nodes, edges) := g.lane p
    let pin : NodeId → Option Nat
      | .record id =>
        -- The column of the original, when the lane that writes it is above.
        (p.origin pipelines id).bind fun writer =>
          acc.findSome? fun (q, _, placed) =>
            if q == writer then placed.lookup (.record id) else none
      | _ => none
    let col := column edges pin nodes.length nodes.length
    let routed := edges.map (·.routed col)
    let waypoints := routed.flatMap fun e => e.via.filterMap fun
      | .waypoint r m c => some (NodeId.waypoint r m c, c)
      | _ => none
    acc ++ [(p, routed, nodes.map (fun n => (n, col n)) ++ waypoints)]) []
  let count := (parts.flatMap fun (_, _, placed) => placed.map (·.2 + 1)).foldl max 0
  let stacked := parts.map fun (p, edges, placed) =>
    (p, edges, g.stacks placed (edges.flatMap (·.hops)) count)
  let widthOf (c : Nat) := (stacked.flatMap fun (p, _, cols) =>
    (cols.getD c []).map fun n => (g.sizeOf p n).1).foldl max 0
  let leftOf (c : Nat) := margin + ((List.range c).map fun j => widthOf j + colGap).sum
  let width := max (leftOf count - colGap + margin) legendW
  let stackH (p : Pipeline) (col : List NodeId) :=
    (col.map fun n => (g.sizeOf p n).2 + rowGap).sum - rowGap
  let place (acc : List Lane × Nat) (part : Pipeline × List Edge × List (List NodeId)) :=
    let (p, edges, cols) := part
    let inner := (cols.map (stackH p)).foldl max moduleH
    let mid := acc.2 + laneHeader + inner / 2
    let nodes := cols.zipIdx.flatMap fun (col, c) =>
      let tops := col.foldl (fun (ys : List Nat × Nat) n => (ys.1 ++ [ys.2], ys.2 + (g.sizeOf p n).2 + rowGap))
        ([], mid - stackH p col / 2)
      (col.zip tops.1).map fun (n, y) =>
        let (w, h) := g.sizeOf p n
        -- A waypoint spans its column, so the arrow through it runs level across it.
        let w := match n with | .waypoint .. => widthOf c | _ => w
        (⟨n, c, ⟨leftOf c + (widthOf c - w) / 2, y, w, h⟩⟩ : Placed)
    let frame : Box := ⟨8, acc.2, width - 16, laneHeader + inner + 16⟩
    (acc.1 ++ [⟨p, frame, nodes, edges⟩], acc.2 + frame.h + laneGap)
  let (lanes, bottom) := stacked.foldl place ([], 8)
  let pairs := lanes.zipIdx.flatMap fun (lane, i) => lane.nodes.filterMap fun n =>
    match n.node with
    | .record id =>
      -- From the nearest lane above that shows the record, no higher than the one writing it.
      (lane.pipeline.origin pipelines id).bind fun writer =>
        (((lanes.take i).dropWhile (·.pipeline != writer)).reverse.findSome? fun above =>
          above.nodes.find? (·.node == n.node)).map fun original => (id, original, n)
    | _ => none
  -- The lines left of one column each get their own height in the gap.
  let same := pairs.map fun (id, original, copy) =>
    let inside := pairs.filter fun (_, o, c) => c.column == copy.column && o.box.y < original.box.y
    (⟨id, original.box, copy.box, leftOf copy.column - sameGap * (inside.length + 1)⟩ : SameRecord)
  { graph := g, lanes, same, width, height := bottom - laneGap + legendH + 8 }

/-- Every contract plane the diagram names, so the caller can check each has a link target. -/
def Layout.planes (l : Layout) : List PlaneRow :=
  (l.lanes.flatMap fun lane => lane.nodes.flatMap fun n =>
    match n.node with
    | .record id => l.graph.planesIn lane.pipeline id
    | .module _ => []
    | .waypoint .. => [])

/-! ## Drawing -/

/-- A neutral SVG tree, for the caller to turn into its own markup type. -/
inductive Svg where
  /-- An element with its attributes and children. -/
  | element (name : String) (attrs : List (String × String)) (kids : List Svg)
  /-- Character data, not yet escaped. -/
  | text (s : String)
deriving Repr, Inhabited

/-- Where the caller's page has a target for a module or a plane. -/
structure Links where
  /-- The section that describes a module. -/
  module : ModuleId → Option Href
  /-- The contract table row of a plane. -/
  plane : PlaneRow → Option Href

namespace Svg

def textAt (x y size : Nat) (anchor : String) (kids : List Svg)
    (extra : List (String × String) := []) : Svg :=
  .element "text" ([("x", toString x), ("y", toString y), ("text-anchor", anchor),
    ("font-family", "sans-serif"), ("fill", "#111"), ("font-size", toString size)] ++ extra) kids

def linked (href : Option Href) (title : String) (body : Svg) : Svg :=
  match href with
  | some h => .element "a" [("href", h.url)] [.element "title" [] [.text title], body]
  | none => body

/-- Plane names separated by commas, each a link to its row when the row resolves. The link
color is left to CSS, so a renderer that makes no links inside an SVG shows plain text. -/
def planes (links : Links) (rows : List PlaneRow) : List Svg :=
  (rows.map fun r =>
    match links.plane r with
    | some h => linked (some h) s!"Plane {r.plane.name}"
        (.element "tspan" [("class", "plane-link")] [.text r.plane.name])
    | none => .text r.plane.name).intersperse (.text ", ")

/-- A module: a rounded box with its identifier and label. -/
def moduleNode (links : Links) (m : ModuleSpec) (b : Box) : Svg :=
  linked (links.module m.id) s!"{m.id.id}: {m.label.text}" <|
    .element "g" [("class", "node module")] [
      .element "rect" [("x", toString b.x), ("y", toString b.y), ("width", toString b.w),
        ("height", toString b.h), ("rx", "6"), ("fill", "#eef3fb"), ("stroke", "#3b5b92"),
        ("stroke-width", "1.2")] [],
      textAt b.cx (b.y + 17) 13 "middle" [.text m.id.id],
      textAt b.cx (b.y + 32) 11 "middle" [.text m.label.text]]

/-- How a record came to a pipeline. -/
inductive Origin where
  /-- A module of the pipeline writes it. -/
  | written
  /-- A module of another pipeline wrote it. -/
  | imported
  /-- It is supplied from outside the workflow. -/
  | ancillary
deriving Repr, Inhabited, BEq

/-- The outline of a data record: a page with a folded corner. A record from another
pipeline is dashed; an ancillary record is dashed and gray. -/
def page (origin : Origin) (b : Box) : List Svg :=
  let f := 9
  let (fill, stroke) := if origin == .ancillary then ("#f4f4f4", "#777") else ("#fff8e1", "#8a6a14")
  let dash := if origin == .written then [] else [("stroke-dasharray", "4 3")]
  [.element "path" ([("d", s!"M{b.x} {b.y} H{b.x + b.w - f} L{b.x + b.w} {b.y + f} \
      V{b.y + b.h} H{b.x} Z"), ("fill", fill), ("stroke", stroke), ("stroke-width", "1.2")] ++ dash) [],
   .element "path" [("d", s!"M{b.x + b.w - f} {b.y} V{b.y + f} H{b.x + b.w}"), ("fill", "none"),
      ("stroke", stroke), ("stroke-width", "1")] []]

/-- A data record: where it comes from (its product when it is ancillary, else the module
that writes it, with the pipeline when that is another one), then its planes. -/
def recordNode (links : Links) (rows : List PlaneRow) (id : RecordId) (source : Option Label)
    (b : Box) : Svg :=
  let caption (s : String) :=
    [textAt (b.x + 8) (b.y + 17) 10 "start" [.text s] [("font-style", "italic")]]
  let (origin, title) := match id, source with
    | .ancillary p, _ => (Origin.ancillary, caption p.name)
    | .produced m, some o => (.imported, caption s!"written by {m.id} ({o.text})")
    | .produced m, none => (.written, caption s!"written by {m.id}")
  let lines := planeLines rows
  let body := lines.zipIdx.map fun (line, i) =>
    textAt (b.x + 8) (b.y + 17 + 14 * (i + title.length)) 11 "start"
      (planes links line ++ (if i + 1 < lines.length then [.text ","] else []))
  .element "g" [("class", match origin with
      | .written => "node record" | .imported => "node record imported"
      | .ancillary => "node record ancillary")]
    (page origin b ++ title ++ body)

def arrow (cls d color : String) (dashed : Bool) : Svg :=
  .element "path" ([("class", cls), ("d", d), ("fill", "none"), ("stroke", color),
    ("stroke-width", "1.3"), ("marker-end", s!"url(#workflow-arrow-{cls})")] ++
    (if dashed then [("stroke-dasharray", "5 3")] else [])) []

/-- A lane's arrows, each from the right side of its source to the left side of its target,
level across any column between the two.
The ends on one side of a box are spread, so no two arrows share a point. -/
def edges (lane : Lane) : List Svg :=
  let boxOf (n : NodeId) := ((lane.nodes.find? (·.node == n)).map (·.box)).getD default
  -- Ranked by arrow and not by far end, so two arrows between the same boxes stay apart.
  let port (b : Box) (others : List Edge) (far : Edge → NodeId) (e : Edge) : Nat :=
    let sorted := others.mergeSort fun a c => (boxOf (far a)).cy ≤ (boxOf (far c)).cy
    let step := min 9 ((b.h - 12) / sorted.length)
    (2 * b.cy + 2 * step * sorted.findIdx (· == e) - step * (sorted.length - 1)) / 2
  lane.edges.map fun e =>
    let (s, t) := (boxOf e.source, boxOf e.target)
    let next (o : Edge) := o.via.head?.getD o.target
    let prev (o : Edge) := o.via.getLast?.getD o.source
    let ys := port s (lane.edges.filter (·.source == e.source)) next e
    let yt := port t (lane.edges.filter (·.target == e.target)) prev e
    let across := String.join <| e.via.map fun w =>
      let b := boxOf w
      s!"L{b.x} {b.cy} L{b.x + b.w} {b.cy} "
    arrow "edge" s!"M{s.x + s.w} {ys} {across}L{t.x} {yt}" "#444" (e.basis == .declared)

/-- The line from a record down to its copy in a lane below: out of the left side of the
original, down the gap, into the left side of the copy. -/
def sameRecord (s : SameRecord) : Svg :=
  arrow "seam" s!"M{s.original.x} {s.original.y + s.original.h - 7} H{s.x} V{s.copy.y + 7} \
    H{s.copy.x}" "#a2432a" true

/-- The key to the shapes, under the lanes. -/
def legend (y : Nat) : List Svg :=
  let label (x : Nat) (s : String) := textAt x (y + 11) 11 "start" [.text s]
  [.element "rect" [("x", "20"), ("y", toString y), ("width", "24"), ("height", "14"), ("rx", "4"),
      ("fill", "#eef3fb"), ("stroke", "#3b5b92"), ("stroke-width", "1.2")] [],
   label 50 "module"] ++
  page .written ⟨120, y, 24, 14⟩ ++ [label 150 "data record a module writes"] ++
  page .ancillary ⟨330, y, 24, 14⟩ ++ [label 360 "ancillary data record"] ++
  page .imported ⟨500, y, 24, 14⟩ ++ [label 530 "record from another pipeline"] ++
  [arrow "edge" s!"M710 {y + 7} L744 {y + 7}" "#444" false, label 750 "reads or writes",
   arrow "edge" s!"M860 {y + 7} L894 {y + 7}" "#444" true, label 900 "declared lookup",
   arrow "seam" s!"M1010 {y + 7} L1044 {y + 7}" "#a2432a" true, label 1050 "the same record"]

end Svg

/-- The diagram as an SVG tree. -/
def Layout.svg (l : Layout) (links : Links) : Svg :=
  let marker (cls color : String) := Svg.element "marker" [("id", s!"workflow-arrow-{cls}"),
      ("viewBox", "0 0 10 10"), ("refX", "9"), ("refY", "5"), ("markerWidth", "7"),
      ("markerHeight", "7"), ("orient", "auto-start-reverse")]
    [.element "path" [("d", "M0 0 L10 5 L0 10 z"), ("fill", color)] []]
  let lanes := l.lanes.map fun lane =>
    let f := lane.frame
    Svg.element "g" [("class", "lane")] <|
      [.element "rect" [("fill", "none"), ("stroke", "#c8c8c8"), ("x", toString f.x),
          ("y", toString f.y), ("width", toString f.w), ("height", toString f.h), ("rx", "8")] [],
       Svg.textAt 20 (f.y + 22) 15 "start" [.text lane.pipeline.title.text],
       Svg.textAt 20 (f.y + 40) 12 "start" [.text lane.pipeline.cadence.text]] ++
      Svg.edges lane ++
      -- Left to right, then top to bottom, so the tab order follows the workflow.
      (lane.nodes.mergeSort fun a b =>
        a.column < b.column || (a.column == b.column && a.box.y ≤ b.box.y)).filterMap fun n =>
        match n.node with
        | .module id => (l.graph.modules.find? (·.id == id)).map (Svg.moduleNode links · n.box)
        | .record id => some (Svg.recordNode links (l.graph.planesIn lane.pipeline id) id
            ((lane.pipeline.origin (l.lanes.map (·.pipeline)) id).map (·.title)) n.box)
        | .waypoint .. => none
  .element "svg" [("class", "workflow-diagram"), ("viewBox", s!"0 0 {l.width} {l.height}"),
      ("role", "group"),
      ("aria-label", "Workflow diagram: the modules of each pipeline and the data records \
        they read and write; each module links to its section and each plane to its contract row")]
    ([.element "defs" [] [marker "edge" "#444", marker "seam" "#a2432a"]] ++ lanes ++
      l.same.map Svg.sameRecord ++
      Svg.legend (l.height - legendH + 6))


/-! ## Markup -/

/-- Escapes character data; `quotes` also escapes the double quote, for an attribute value. -/
def escape (quotes : Bool) (s : String) : String :=
  String.join <| s.toList.map fun
    | '&' => "&amp;" | '<' => "&lt;" | '>' => "&gt;"
    | '"' => if quotes then "&quot;" else "\""
    | c => c.toString

/-- The tree as SVG markup, to embed in an HTML page. -/
partial def Svg.render : Svg → String
  | .text s => escape false s
  | .element name attrs kids =>
    let open_ := name ++ String.join (attrs.map fun (k, v) => s!" {k}=\"{escape true v}\"")
    if kids.isEmpty then s!"<{open_}/>"
    else s!"<{open_}>{String.join (kids.map render)}</{name}>"

/-- The tree as a standalone SVG file: the root element declares the SVG namespace. -/
def Svg.document : Svg → String
  | .element name attrs kids =>
    (Svg.element name (("xmlns", "http://www.w3.org/2000/svg") :: attrs) kids).render ++ "\n"
  | t => t.render

/-- The class of the block a page wraps the diagram in, so a wide diagram scrolls. -/
def wrapClass : String := "workflow-diagram-wrap"

/-- The rules for the diagram's classes. Colors are attributes on the SVG elements, since
some PDF renderers do not style inline SVG from CSS; the font is left to the page. -/
def styleSheet : String := r#"
.workflow-diagram-wrap { overflow-x: auto; margin: 1rem 0; }
.workflow-diagram { width: 100%; min-width: 1200px; height: auto; display: block; }
.workflow-diagram a:hover .node rect, .workflow-diagram a:focus .node rect { fill: #cfe0fb; }
.workflow-diagram .plane-link { fill: #1f4e9c; }
.workflow-diagram a:hover .plane-link, .workflow-diagram a:focus .plane-link { text-decoration: underline; }
"#

end PropertyKindCalculus.Workflow

end Interface
