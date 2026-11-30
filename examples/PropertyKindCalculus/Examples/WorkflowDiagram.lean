/-
# Worked example: a workflow diagram from ingest contracts

Three modules in two pipelines, declared only by their `IngestContract`s and their
allocation, and what `PropertyKindCalculus.Workflow` derives from them as *checked* facts:

  1. **The reads follow from the contracts.** The acquisition reads the calibration's
     record because its input planes carry the names and kinds the calibration writes; the
     plane no module writes belongs to its external product, an ancillary record; the one
     read no input contract shows is a declared `Lookup`.
  2. **A pipeline's lane shows what it runs and what it reads.** The calibration record is
     written in the first lane and drawn again in the second, which reads it, with only
     the planes read there.
  3. **A record sits directly above its copy.** The two drawings of the calibration record
     share a column, joined by one line.
  4. **An inconsistent specification is refused by name**, never drawn wrong.

Like the other examples, this module imports the library as any client would.
-/

module

public import PropertyKindCalculus.Workflow
meta import PropertyKindCalculus.Workflow

@[expose] public section Blanket

namespace PropertyKindCalculus.Examples.WorkflowDiagram

open PropertyKindCalculus
open PropertyKindCalculus.Workflow

/-! ## Kinds and contracts -/

def rawCount : KindOfProperty := { id := "raw count", scale := .ratio }
def gain : KindOfProperty := { id := "gain", scale := .ratio }
def darkLevel : KindOfProperty := { id := "dark level", scale := .ratio }
def radiance : KindOfProperty := { id := "radiance", scale := .ratio }
def meanRadiance : KindOfProperty := { id := "mean radiance", scale := .ratio }

/-- What the calibration writes, once per instrument; `temperature` is read by no module. -/
def calibrationOut : IngestContract where
  interface := "example.calibration.output (3,H,W)"
  slots := [IngestContract.slot gain "gain" "by construction" "radiance per count",
            IngestContract.slot darkLevel "dark" "by construction" "counts",
            IngestContract.nominalSlot "temperature" "by construction" "detector setting"]

/-- What the acquisition reads: the sensor's counts and the two calibration planes. -/
def acquisitionIn : IngestContract where
  interface := "example.acquisition.input (3,H,W)"
  slots := [IngestContract.slot rawCount "counts" "checked at the gate: finiteness" "counts",
            IngestContract.slot gain "gain" "checked at the gate: positive" "radiance per count",
            IngestContract.slot darkLevel "dark" "checked at the gate: finiteness" "counts"]

def acquisitionOut : IngestContract where
  interface := "example.acquisition.output (2,H,W)"
  slots := [IngestContract.slot radiance "radiance" "by construction" "W m-2 sr-1",
            IngestContract.nominalSlot "valid" "by construction" "1 where the pixel is usable"]

def averageIn : IngestContract where
  interface := "example.average.input (1,H,W)"
  slots := [IngestContract.slot radiance "radiance" "checked at the gate: finiteness" "W m-2 sr-1"]

def averageOut : IngestContract where
  interface := "example.average.output (1,h,w)"
  slots := [IngestContract.slot meanRadiance "mean_radiance" "by construction" "W m-2 sr-1"]

/-! ## The specification -/

def calibrationId : ModuleId := ⟨"cal"⟩
def acquisitionId : ModuleId := ⟨"acq"⟩
def averageId : ModuleId := ⟨"avg"⟩

/-- The modules in execution order; only the acquisition ingests an external product. -/
def modules : List ModuleSpec :=
  [{ id := calibrationId, label := ⟨"calibration"⟩, product := none, input := none,
     output := calibrationOut },
   { id := acquisitionId, label := ⟨"acquisition"⟩, product := some ⟨"Sensor frame"⟩,
     input := some acquisitionIn, output := acquisitionOut },
   { id := averageId, label := ⟨"average"⟩, product := none, input := some averageIn,
     output := averageOut }]

/-- The average masks by the acquisition's `valid` plane, which its input contract omits. -/
def lookups : List Lookup := [⟨averageId, acquisitionId, [⟨"valid"⟩]⟩]

/-- Two pipelines on different schedules. -/
def pipelines : List Pipeline :=
  [⟨⟨"Calibration"⟩, ⟨"once per instrument"⟩, [calibrationId]⟩,
   ⟨⟨"Measurement"⟩, ⟨"per sensor frame"⟩, [acquisitionId, averageId]⟩]

def spec : Spec := { modules, lookups, pipelines }

/-- The laid-out diagram, or why the specification makes no graph. -/
def layout : Except String Layout := spec.graph.map (·.layout pipelines)

/-! ## The derived reads -/

/-- A record's name in the checks: its module's identifier, or its product. -/
def recordName : RecordId → String
  | .produced m => m.id
  | .ancillary p => p.name

/-- Each read as (record, reader, planes, declared). -/
def readsOf (g : Graph) : List (String × String × List String × Bool) :=
  g.reads.map fun r =>
    (recordName r.record, r.reader.id, r.planes.map (·.name), r.basis == .declared)

#guard (spec.graph.map readsOf).toOption == some [
  ("cal", "acq", ["gain", "dark"], false),
  ("Sensor frame", "acq", ["counts"], false),
  ("acq", "avg", ["radiance"], false),
  ("acq", "avg", ["valid"], true)]

-- The records: the one ancillary product first, then one per module.
#guard (spec.graph.map fun g => g.records.map fun r =>
    (recordName r.id, r.planes.map (·.key))).toOption == some [
  ("Sensor frame", ["acq-in-counts"]),
  ("cal", ["cal-out-gain", "cal-out-dark", "cal-out-temperature"]),
  ("acq", ["acq-out-radiance", "acq-out-valid"]),
  ("avg", ["avg-out-mean_radiance"])]

/-! ## The lanes -/

/-- A lane as its modules and the records it shows. -/
def laneNodes (lane : Lane) : List (String × String) :=
  lane.nodes.filterMap fun n =>
    match n.node with
    | .record id => some ("record", recordName id)
    | .module m => some ("module", m.id)
    | .waypoint .. => none

-- Each lane shows its own modules and records, and as records what it reads from outside.
#guard (layout.map fun l => l.lanes.map laneNodes).toOption == some [
  [("module", "cal"), ("record", "cal")],
  [("record", "cal"), ("record", "Sensor frame"), ("module", "acq"), ("record", "acq"),
    ("module", "avg"), ("record", "avg")]]

-- The calibration record shows all its planes where it is written, and the planes read
-- where it is a copy.
#guard (layout.map fun l => l.lanes.map fun lane =>
    (l.graph.planesIn lane.pipeline (.produced calibrationId)).map (·.plane.name)).toOption ==
  some [["gain", "dark", "temperature"], ["gain", "dark"]]

-- The record read from the lane above sits directly below the record it is.
#guard (layout.map fun l => l.same.map fun s =>
    (recordName s.record, s.original.x == s.copy.x, decide (s.original.y < s.copy.y))).toOption ==
  some [("cal", true, true)]

/-! ## The refusals -/

/-- The error a specification is refused with, if it is. -/
def refusal (s : Spec) : Option String :=
  match s.graph with
  | .ok _ => none
  | .error e => some e

#guard refusal spec == none

-- A plane no earlier module writes needs an external product to belong to.
#guard refusal { spec with modules := modules.map fun m => { m with product := none } } ==
  some "module acq reads [counts], which no earlier module writes, and names no external product"

-- A lookup names planes its producer writes.
#guard refusal { spec with lookups := [⟨averageId, acquisitionId, [⟨"gain"⟩]⟩] } ==
  some "lookup by avg: acq does not write [gain]"

-- A pipeline's members are modules, and every record a member reads is run by some pipeline.
#guard refusal { spec with pipelines := [⟨⟨"Extra"⟩, ⟨"never"⟩, [⟨"none"⟩]⟩] } ==
  some "pipeline Extra: no module none"
#guard refusal { spec with pipelines := pipelines.drop 1 } ==
  some "pipeline Measurement: acq reads the record of cal, which no pipeline runs"
#guard refusal { spec with lookups := [⟨⟨"none"⟩, acquisitionId, [⟨"valid"⟩]⟩] } ==
  some "lookup of acq: no module none"

/-! ## Planes read under another name -/

/-- A second writer of the radiance kind, and an average that reads it as `signal`. -/
def renamed : Spec :=
  { spec with
    modules := modules.take 2 ++
      [{ id := ⟨"flat"⟩, label := ⟨"flat field"⟩, product := none, input := some averageIn,
         output := { averageIn with slots :=
           [IngestContract.slot radiance "flat_radiance" "by construction" "W m-2 sr-1"] } },
       { id := averageId, label := ⟨"average"⟩, product := none, output := averageOut,
         input := some { averageIn with slots :=
           [IngestContract.slot radiance "signal" "checked at the gate" "W m-2 sr-1"] } }]
    lookups := []
    pipelines := [pipelines[0]!, ⟨⟨"Measurement"⟩, ⟨"per sensor frame"⟩, [acquisitionId, averageId]⟩,
      ⟨⟨"Flat field"⟩, ⟨"on request"⟩, [⟨"flat"⟩]⟩] }

/-- The reads of the average. -/
def averageReads (s : Spec) : Option (List (String × List String)) :=
  s.graph.toOption.map fun g =>
    (readsOf g).filterMap fun (rec, reader, planes, _) =>
      if reader == "avg" then some (rec, planes) else none

-- By kind alone the latest writer is taken, and the read names the record's plane.
#guard averageReads renamed == some [("flat", ["flat_radiance"])]

-- A plane of the input's own name with a later writer of its kind: a binding is asked for.
#guard refusal { renamed with modules := renamed.modules.map fun m =>
    if m.id == averageId then { m with input := some averageIn } else m } ==
  some "module avg reads radiance, which acq writes, but the later [flat] write its kind too, \
    and no binding says which"

/-- The average is meant to read the acquisition's radiance. -/
def binding : Binding := ⟨averageId, ⟨"signal"⟩, acquisitionId, ⟨"radiance"⟩⟩

#guard averageReads { renamed with bindings := [binding] } == some [("acq", ["radiance"])]

-- A binding names an input plane once, an earlier module and a plane of the same kind it writes.
#guard refusal { renamed with bindings := [{ binding with plane := ⟨"radiance"⟩ }] } ==
  some "binding: avg has no input plane radiance"
#guard refusal { renamed with bindings :=
    [binding, { binding with producer := ⟨"flat"⟩, source := ⟨"flat_radiance"⟩ }] } ==
  some "binding: avg.signal is bound more than once"
#guard refusal { renamed with bindings := [{ binding with producer := averageId }] } ==
  some "binding of avg.signal: no earlier module avg"
#guard refusal { renamed with bindings := [{ binding with source := ⟨"valid"⟩ }] } ==
  some "binding of avg.signal: acq writes no plane valid of its kind"

-- Two planes of the kind in the record read, and no name to choose by: a binding is asked for.
#guard refusal { renamed with modules := renamed.modules.map fun m =>
    if m.id == averageId then m else { m with output := { m.output with slots := m.output.slots ++
      [IngestContract.slot radiance "spare" "by construction" "W m-2 sr-1"] } } } ==
  some "module avg reads signal, which matches [flat_radiance, spare] of flat by kind alone, \
    and no binding says which"

/-- The acquisition's record read from a lane above the one writing it and from one below. -/
def around : List Pipeline :=
  [⟨⟨"Flat field"⟩, ⟨"on request"⟩, [⟨"flat"⟩]⟩,
   ⟨⟨"Measurement"⟩, ⟨"per sensor frame"⟩, [calibrationId, acquisitionId]⟩,
   ⟨⟨"Average"⟩, ⟨"daily"⟩, [averageId]⟩]

-- Only the copy below is joined to the original, and it takes the original's column.
#guard (({ renamed with bindings := [binding], pipelines := around } : Spec).graph.map fun g =>
    (g.layout around).same.map fun s =>
      (recordName s.record, s.original.x == s.copy.x, decide (s.original.y < s.copy.y))).toOption ==
  some [("acq", true, true)]

/-! ## A long chain -/

/-- Thirty modules, each reading the one before through its contract and through a lookup. -/
def chain : Spec :=
  let ids : List ModuleId := (List.range 30).map fun i => ⟨s!"m{i}"⟩
  { modules := ids.zipIdx.map fun (id, i) =>
      { id, label := ⟨"step"⟩, product := none, output := acquisitionOut,
        input := if i == 0 then none else some averageIn }
    lookups := (ids.zip (ids.drop 1)).map fun (a, b) => ⟨b, a, [⟨"valid"⟩]⟩
    pipelines := [⟨⟨"Chain"⟩, ⟨"once"⟩, ids⟩] }

-- Two arrows between the same pair do not double the layout work at each step.
#guard (chain.graph.map fun g => (g.layout chain.pipelines).lanes.map (·.nodes.length)).toOption ==
  some [60]

/-! ## The drawing -/

/-- Link targets as a page would supply them: a section per module, a table row per plane. -/
def links : Links :=
  { module := fun id => some ⟨s!"#module-{id.id}"⟩
    plane := fun row => some ⟨s!"#{row.key}"⟩ }

/-- The diagram as a standalone SVG file. -/
def svgDocument : Except String String := layout.map (·.svg links |>.document)

-- Every plane the diagram names, for a caller to check each has a link target.
#guard (layout.map fun l => l.planes.map (·.key)).toOption == some [
  "cal-out-gain", "cal-out-dark", "cal-out-temperature", "cal-out-gain", "cal-out-dark",
  "acq-in-counts", "acq-out-radiance", "acq-out-valid", "avg-out-mean_radiance"]

-- The contract read and the lookup of the same record are two arrows, not one over the other.
#guard (layout.map fun l =>
    let paths := (l.lanes.flatMap Svg.edges).map (·.render)
    paths.length == 7 && paths.eraseDups.length == 7).toOption == some true

-- The markup is one `svg` element of the neutral class, with text escaped.
#guard (svgDocument.map fun s =>
    s.startsWith "<svg xmlns=\"http://www.w3.org/2000/svg\" class=\"workflow-diagram\"" &&
    s.endsWith "</svg>\n").toOption == some true
#guard (Svg.element "a" [("href", "x?a=1&b=\"2\"")] [.text "1 < 2 & \"3\""]).render ==
  "<a href=\"x?a=1&amp;b=&quot;2&quot;\">1 &lt; 2 &amp; \"3\"</a>"

end PropertyKindCalculus.Examples.WorkflowDiagram

end Blanket
