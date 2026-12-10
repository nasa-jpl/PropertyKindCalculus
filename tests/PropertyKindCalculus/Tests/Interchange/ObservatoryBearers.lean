module

public import PropertyKindCalculus
public import PropertyKindCalculus.Paradigm.TapeGraph

/-! # `PropertyKindCalculus.Tests.Interchange.ObservatoryBearers` — generated from the SysML v2 PKC model `ObservatoryBearers`

Written by `PropertyKindCalculus.Interchange.EmitLean`; the kernel's acceptance of this module is
the calculus's verdict on the model. Do not edit — re-import the model instead. -/

@[expose] public section Blanket

namespace ObservatoryBearers

open PropertyKindCalculus

-- source: PropertyKindCalculus.Iso80000.Part4.mass
/-- dimension: mass^1 -/
def mass : KindOfProperty :=
  { id := "mass", scale := .ratio, examPrinciple := none }

def detectorGain : KindOfProperty :=
  { id := "detector gain", scale := .ratio, examPrinciple := none }

def rawSignal : KindOfProperty :=
  { id := "raw signal", scale := .ratio, examPrinciple := none }

def collectedCharge : KindOfProperty :=
  { id := "collected charge", scale := .ratio, examPrinciple := none }

def observing : Provenance.Contract String String where
  name := "observing"
  members := []
  ports := [⟨"Signal.counts", "rawSignal", .input⟩, ⟨"Signal.gain", "detectorGain", .input⟩, ⟨"Signal.result", "collectedCharge", .output⟩, ⟨"MassMargin.limit", "mass", .input⟩, ⟨"MassMargin.total", "mass", .input⟩, ⟨"MassMargin.result", "mass", .output⟩, ⟨"Subsystem.mass", "mass", .input⟩]
  exits := ["Signal.result", "MassMargin.result"]
  deciders := []
  aggregations := [("Subsystem.mass", .extensive), ("Signal.gain", .intensive)]
  suppliers := []
  role := .model

-- `observing` states no hypergraph (`hypergraph = false`): a contract only, no wiring verdict.

def labelling : Provenance.Contract String String where
  name := "labelling"
  members := []
  ports := [⟨"labelled.counts", "rawSignal", .input⟩]
  exits := []
  deciders := []
  aggregations := []
  suppliers := []
  role := .model

-- `labelling` states no hypergraph (`hypergraph = false`): a contract only, no wiring verdict.

def racks : Provenance.Contract String String where
  name := "racks"
  members := []
  ports := [⟨"Rack.shelf.weight", "mass", .input⟩]
  exits := []
  deciders := []
  aggregations := [("Rack.shelf.weight", .extensive)]
  suppliers := []
  role := .model

-- `racks` states no hypergraph (`hypergraph = false`): a contract only, no wiring verdict.

def tanks : Provenance.Contract String String where
  name := "tanks"
  members := []
  ports := [⟨"BigTank.volume", "mass", .input⟩]
  exits := []
  deciders := []
  aggregations := [("BigTank.volume", .extensive)]
  suppliers := []
  role := .model

-- `tanks` states no hypergraph (`hypergraph = false`): a contract only, no wiring verdict.

def crates : Provenance.Contract String String where
  name := "crates"
  members := []
  ports := [⟨"Crate.tank.volume", "mass", .input⟩]
  exits := []
  deciders := []
  aggregations := [("Crate.tank.volume", .extensive)]
  suppliers := []
  role := .model

-- `crates` states no hypergraph (`hypergraph = false`): a contract only, no wiring verdict.

/-! ## Bearers: whose quantity each operand is, and the same-system verdict on each formula -/

/-- The systems the model declares: a whole and its listed parts under a sort. -/
def bearerSystems : List SameSystem.SystemDecl := [⟨⟨"northSystem"⟩, ⟨"observatory"⟩, ⟨"observatory"⟩, [⟨"telescope"⟩]⟩,
  ⟨⟨"southSystem"⟩, ⟨"observatory"⟩, ⟨"southObservatory"⟩, [⟨"southTelescope"⟩]⟩,
  ⟨⟨"Crossing::southChain"⟩, ⟨"detector chain"⟩, ⟨"Crossing::detector"⟩, [⟨"Crossing::processor"⟩]⟩]

/-- The features the formulas and links reach: path, owner, crossing, stated bearer. -/
def bearerSites : List SameSystem.Site := [⟨⟨"southObservatory.rawCounts"⟩, .individual ⟨"southObservatory"⟩, .stays, none⟩,
  ⟨⟨"southObservatory.detectorGain"⟩, .individual ⟨"southObservatory"⟩, .stays, none⟩,
  ⟨⟨"observatory.detectorGain"⟩, .individual ⟨"observatory"⟩, .stays, none⟩,
  ⟨⟨"southObservatory.massLimit"⟩, .individual ⟨"southObservatory"⟩, .stays, none⟩,
  ⟨⟨"southTelescope.primaryMirror.mass"⟩, .individual ⟨"southTelescope"⟩, .stays, none⟩,
  ⟨⟨"southTelescope.instrumentCluster.mass"⟩, .individual ⟨"southTelescope"⟩, .stays, none⟩,
  ⟨⟨"southTelescope.mountControl.mass"⟩, .individual ⟨"southTelescope"⟩, .stays, none⟩,
  ⟨⟨"telescope.primaryMirror.mass"⟩, .individual ⟨"telescope"⟩, .stays, none⟩,
  ⟨⟨"telescope.instrumentCluster.mass"⟩, .individual ⟨"telescope"⟩, .stays, none⟩,
  ⟨⟨"telescope.mountControl.mass"⟩, .individual ⟨"telescope"⟩, .stays, none⟩,
  ⟨⟨"plainSouth.rawCounts"⟩, .usage ⟨"plainSouth"⟩, .stays, none⟩,
  ⟨⟨"plainNorth.detectorGain"⟩, .usage ⟨"plainNorth"⟩, .stays, none⟩,
  ⟨⟨"plainSouth.detectorGain"⟩, .usage ⟨"plainSouth"⟩, .stays, none⟩,
  ⟨⟨"Crossing::processor.feed.counts"⟩, .individual ⟨"Crossing::processor"⟩, .crosses, none⟩,
  ⟨⟨"Crossing::processor.gain"⟩, .individual ⟨"Crossing::processor"⟩, .stays, none⟩,
  ⟨⟨"Crossing::northProcessor.feed.counts"⟩, .individual ⟨"Crossing::northProcessor"⟩, .crosses, none⟩,
  ⟨⟨"Crossing::northProcessor.gain"⟩, .individual ⟨"Crossing::northProcessor"⟩, .stays, none⟩,
  ⟨⟨"Crossing::northProcessor.received"⟩, .individual ⟨"Crossing::northProcessor"⟩, .crosses, none⟩,
  ⟨⟨"Crossing::northProcessor.spare.counts"⟩, .individual ⟨"Crossing::northProcessor"⟩, .crosses, none⟩,
  ⟨⟨"Crossing::northProcessor.labelled.counts"⟩, .individual ⟨"Crossing::northProcessor"⟩, .crosses, some (.individual ⟨"Crossing::detector"⟩)⟩,
  ⟨⟨"Crossing::detector.gain"⟩, .individual ⟨"Crossing::detector"⟩, .stays, none⟩,
  ⟨⟨"Nested::rack1.shelf.weight"⟩, .usage ⟨"Nested::rack1"⟩, .stays, none⟩,
  ⟨⟨"Nested::rack2.shelf.weight"⟩, .usage ⟨"Nested::rack2"⟩, .stays, none⟩,
  ⟨⟨"Nested::rack1.sensor.reading"⟩, .individual ⟨"Nested::rack1.sensor"⟩, .stays, none⟩,
  ⟨⟨"Nested::rack2.sensor.gain"⟩, .individual ⟨"Nested::rack2.sensor"⟩, .stays, none⟩,
  ⟨⟨"Nested::rack1.sensor.gain"⟩, .individual ⟨"Nested::rack1.sensor"⟩, .stays, none⟩,
  ⟨⟨"Nested::tree.left.left.leaf.reading"⟩, .individual ⟨"Nested::tree.left.left.leaf"⟩, .stays, none⟩,
  ⟨⟨"Nested::tree.right.leaf.gain"⟩, .individual ⟨"Nested::tree.right.leaf"⟩, .stays, none⟩,
  ⟨⟨"Edge::sink.feed.counts"⟩, .individual ⟨"Edge::sink"⟩, .crosses, none⟩,
  ⟨⟨"Edge::sink.gain"⟩, .individual ⟨"Edge::sink"⟩, .stays, none⟩,
  ⟨⟨"Edge::source.measured"⟩, .individual ⟨"Edge::source"⟩, .stays, none⟩,
  ⟨⟨"Edge::loose"⟩, .unknown (.noPart), .stays, none⟩,
  ⟨⟨"Edge::tank1.volume"⟩, .usage ⟨"Edge::tank1"⟩, .stays, none⟩,
  ⟨⟨"Edge::tank2.volume"⟩, .usage ⟨"Edge::tank2"⟩, .stays, none⟩,
  ⟨⟨"Edge::plainTank.volume"⟩, .usage ⟨"Edge::plainTank"⟩, .stays, none⟩,
  ⟨⟨"Edge::crate1.tank.volume"⟩, .usage ⟨"Edge::crate1"⟩, .stays, none⟩,
  ⟨⟨"Edge::crate2.tank.volume"⟩, .usage ⟨"Edge::crate2"⟩, .stays, none⟩,
  ⟨⟨"Crossing::detector.readout.counts"⟩, .individual ⟨"Crossing::detector"⟩, .crosses, none⟩,
  ⟨⟨"Crossing::detector.measured"⟩, .individual ⟨"Crossing::detector"⟩, .stays, none⟩,
  ⟨⟨"Edge::source.readout.counts"⟩, .individual ⟨"Edge::source"⟩, .crosses, none⟩,
  ⟨⟨"Edge::source.gain"⟩, .individual ⟨"Edge::source"⟩, .stays, none⟩]

/-- The features a flow, a binding or a connection relates: source, target. -/
def bearerLinks : List SameSystem.Link := [⟨⟨"Crossing::detector.readout.counts"⟩, ⟨"Crossing::detector.measured"⟩⟩, ⟨⟨"Crossing::detector.readout.counts"⟩, ⟨"Crossing::processor.feed.counts"⟩⟩, ⟨⟨"Crossing::detector.readout.counts"⟩, ⟨"Crossing::northProcessor.received"⟩⟩, ⟨⟨"Crossing::detector.readout.counts"⟩, ⟨"Crossing::northProcessor.feed.counts"⟩⟩, ⟨⟨"Edge::source.readout.counts"⟩, ⟨"Edge::source.measured"⟩⟩, ⟨⟨"Edge::source.readout.counts"⟩, ⟨"Edge::sink.feed.counts"⟩⟩, ⟨⟨"Edge::loose"⟩, ⟨"Edge::source.gain"⟩⟩]

/-- Cases::southCharge = Signal(southObservatory.rawCounts, southObservatory.detectorGain): accepted: same bearer southObservatory -/
theorem Cases__southCharge_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Cases::southCharge"⟩, .other, [⟨"southObservatory.rawCounts"⟩, ⟨"southObservatory.detectorGain"⟩]⟩
      = .sameBearer ⟨"southObservatory"⟩ := by decide

/-- Cases::mixedCharge = Signal(southObservatory.rawCounts, observatory.detectorGain): rejected: different bearers: southObservatory.rawCounts is of southObservatory; observatory.detectorGain is of observatory -/
theorem Cases__mixedCharge_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Cases::mixedCharge"⟩, .other, [⟨"southObservatory.rawCounts"⟩, ⟨"observatory.detectorGain"⟩]⟩
      = .different [⟨⟨"southObservatory.rawCounts"⟩, ⟨"southObservatory"⟩⟩, ⟨⟨"observatory.detectorGain"⟩, ⟨"observatory"⟩⟩] := by decide

/-- Cases::southMargin = MassMargin(southObservatory.massLimit, southTelescope.primaryMirror.mass + southTelescope.instrumentCluster.mass + southTelescope.mountControl.mass): accepted: same system southSystem (sort "observatory") -/
theorem Cases__southMargin_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Cases::southMargin"⟩, .other, [⟨"southObservatory.massLimit"⟩, ⟨"southTelescope.primaryMirror.mass"⟩, ⟨"southTelescope.instrumentCluster.mass"⟩, ⟨"southTelescope.mountControl.mass"⟩]⟩
      = .sameSystem ⟨"southSystem"⟩ ⟨"observatory"⟩ := by decide

/-- Cases::mixedMargin = MassMargin(southObservatory.massLimit, telescope.primaryMirror.mass + telescope.instrumentCluster.mass + telescope.mountControl.mass): rejected: different bearers: southObservatory.massLimit is of southObservatory; telescope.primaryMirror.mass is of telescope; telescope.instrumentCluster.mass is of telescope; telescope.mountControl.mass is of telescope -/
theorem Cases__mixedMargin_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Cases::mixedMargin"⟩, .other, [⟨"southObservatory.massLimit"⟩, ⟨"telescope.primaryMirror.mass"⟩, ⟨"telescope.instrumentCluster.mass"⟩, ⟨"telescope.mountControl.mass"⟩]⟩
      = .different [⟨⟨"southObservatory.massLimit"⟩, ⟨"southObservatory"⟩⟩, ⟨⟨"telescope.primaryMirror.mass"⟩, ⟨"telescope"⟩⟩, ⟨⟨"telescope.instrumentCluster.mass"⟩, ⟨"telescope"⟩⟩, ⟨⟨"telescope.mountControl.mass"⟩, ⟨"telescope"⟩⟩] := by decide

/-- Cases::bothMass = telescope.primaryMirror.mass + telescope.instrumentCluster.mass + telescope.mountControl.mass + southTelescope.primaryMirror.mass + southTelescope.instrumentCluster.mass + southTelescope.mountControl.mass: accepted: aggregation of an extensive kind -/
theorem Cases__bothMass_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Cases::bothMass"⟩, .ofExtensiveKind, [⟨"telescope.primaryMirror.mass"⟩, ⟨"telescope.instrumentCluster.mass"⟩, ⟨"telescope.mountControl.mass"⟩, ⟨"southTelescope.primaryMirror.mass"⟩, ⟨"southTelescope.instrumentCluster.mass"⟩, ⟨"southTelescope.mountControl.mass"⟩]⟩
      = .aggregation := by decide

/-- Cases::plainMixedCharge = Signal(plainSouth.rawCounts, plainNorth.detectorGain): cannot adjudicate: plainSouth is not an individual; plainNorth is not an individual -/
theorem Cases__plainMixedCharge_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Cases::plainMixedCharge"⟩, .other, [⟨"plainSouth.rawCounts"⟩, ⟨"plainNorth.detectorGain"⟩]⟩
      = .cannotAdjudicate [.notIndividual ⟨"plainSouth"⟩, .notIndividual ⟨"plainNorth"⟩] := by decide

/-- Cases::plainCharge = Signal(plainSouth.rawCounts, plainSouth.detectorGain): accepted: same bearer plainSouth -/
theorem Cases__plainCharge_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Cases::plainCharge"⟩, .other, [⟨"plainSouth.rawCounts"⟩, ⟨"plainSouth.detectorGain"⟩]⟩
      = .sameBearer ⟨"plainSouth"⟩ := by decide

/-- Crossing::flowed = Signal(Crossing::processor.feed.counts, Crossing::processor.gain): accepted: same system Crossing::southChain (sort "detector chain") -/
theorem Crossing__flowed_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Crossing::flowed"⟩, .other, [⟨"Crossing::processor.feed.counts"⟩, ⟨"Crossing::processor.gain"⟩]⟩
      = .sameSystem ⟨"Crossing::southChain"⟩ ⟨"detector chain"⟩ := by decide

/-- Crossing::connected = Signal(Crossing::northProcessor.feed.counts, Crossing::northProcessor.gain): rejected: different bearers: Crossing::northProcessor.feed.counts is of Crossing::detector; Crossing::northProcessor.gain is of Crossing::northProcessor -/
theorem Crossing__connected_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Crossing::connected"⟩, .other, [⟨"Crossing::northProcessor.feed.counts"⟩, ⟨"Crossing::northProcessor.gain"⟩]⟩
      = .different [⟨⟨"Crossing::northProcessor.feed.counts"⟩, ⟨"Crossing::detector"⟩⟩, ⟨⟨"Crossing::northProcessor.gain"⟩, ⟨"Crossing::northProcessor"⟩⟩] := by decide

/-- Crossing::receivedCharge = Signal(Crossing::northProcessor.received, Crossing::northProcessor.gain): rejected: different bearers: Crossing::northProcessor.received is of Crossing::detector; Crossing::northProcessor.gain is of Crossing::northProcessor -/
theorem Crossing__receivedCharge_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Crossing::receivedCharge"⟩, .other, [⟨"Crossing::northProcessor.received"⟩, ⟨"Crossing::northProcessor.gain"⟩]⟩
      = .different [⟨⟨"Crossing::northProcessor.received"⟩, ⟨"Crossing::detector"⟩⟩, ⟨⟨"Crossing::northProcessor.gain"⟩, ⟨"Crossing::northProcessor"⟩⟩] := by decide

/-- Crossing::dangling = Signal(Crossing::northProcessor.spare.counts, Crossing::northProcessor.gain): cannot adjudicate: Crossing::northProcessor.spare.counts crosses an interface, and no bearer is stated for it or propagated to it -/
theorem Crossing__dangling_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Crossing::dangling"⟩, .other, [⟨"Crossing::northProcessor.spare.counts"⟩, ⟨"Crossing::northProcessor.gain"⟩]⟩
      = .cannotAdjudicate [.noBearer ⟨"Crossing::northProcessor.spare.counts"⟩ (.unpropagated)] := by decide

/-- Crossing::stated = Signal(Crossing::northProcessor.labelled.counts, Crossing::detector.gain): accepted: same bearer Crossing::detector -/
theorem Crossing__stated_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Crossing::stated"⟩, .other, [⟨"Crossing::northProcessor.labelled.counts"⟩, ⟨"Crossing::detector.gain"⟩]⟩
      = .sameBearer ⟨"Crossing::detector"⟩ := by decide

/-- Nested::weights = Nested::rack1.shelf.weight + Nested::rack2.shelf.weight: accepted: aggregation of an extensive kind -/
theorem Nested__weights_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Nested::weights"⟩, .ofExtensiveKind, [⟨"Nested::rack1.shelf.weight"⟩, ⟨"Nested::rack2.shelf.weight"⟩]⟩
      = .aggregation := by decide

/-- Nested::crossed = Signal(Nested::rack1.sensor.reading, Nested::rack2.sensor.gain): rejected: different bearers: Nested::rack1.sensor.reading is of Nested::rack1.sensor; Nested::rack2.sensor.gain is of Nested::rack2.sensor -/
theorem Nested__crossed_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Nested::crossed"⟩, .other, [⟨"Nested::rack1.sensor.reading"⟩, ⟨"Nested::rack2.sensor.gain"⟩]⟩
      = .different [⟨⟨"Nested::rack1.sensor.reading"⟩, ⟨"Nested::rack1.sensor"⟩⟩, ⟨⟨"Nested::rack2.sensor.gain"⟩, ⟨"Nested::rack2.sensor"⟩⟩] := by decide

/-- Nested::own = Signal(Nested::rack1.sensor.reading, Nested::rack1.sensor.gain): accepted: same bearer Nested::rack1.sensor -/
theorem Nested__own_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Nested::own"⟩, .other, [⟨"Nested::rack1.sensor.reading"⟩, ⟨"Nested::rack1.sensor.gain"⟩]⟩
      = .sameBearer ⟨"Nested::rack1.sensor"⟩ := by decide

/-- Nested::deep = Signal(Nested::tree.left.left.leaf.reading, Nested::tree.right.leaf.gain): rejected: different bearers: Nested::tree.left.left.leaf.reading is of Nested::tree.left.left.leaf; Nested::tree.right.leaf.gain is of Nested::tree.right.leaf -/
theorem Nested__deep_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Nested::deep"⟩, .other, [⟨"Nested::tree.left.left.leaf.reading"⟩, ⟨"Nested::tree.right.leaf.gain"⟩]⟩
      = .different [⟨⟨"Nested::tree.left.left.leaf.reading"⟩, ⟨"Nested::tree.left.left.leaf"⟩⟩, ⟨⟨"Nested::tree.right.leaf.gain"⟩, ⟨"Nested::tree.right.leaf"⟩⟩] := by decide

/-- Edge::relayed = Signal(Edge::sink.feed.counts, Edge::sink.gain): rejected: different bearers: Edge::sink.feed.counts is of Edge::source; Edge::sink.gain is of Edge::sink -/
theorem Edge__relayed_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Edge::relayed"⟩, .other, [⟨"Edge::sink.feed.counts"⟩, ⟨"Edge::sink.gain"⟩]⟩
      = .different [⟨⟨"Edge::sink.feed.counts"⟩, ⟨"Edge::source"⟩⟩, ⟨⟨"Edge::sink.gain"⟩, ⟨"Edge::sink"⟩⟩] := by decide

/-- Edge::bound = Signal(Edge::source.measured, Edge::loose): accepted: same bearer Edge::source -/
theorem Edge__bound_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Edge::bound"⟩, .other, [⟨"Edge::source.measured"⟩, ⟨"Edge::loose"⟩]⟩
      = .sameBearer ⟨"Edge::source"⟩ := by decide

/-- Edge::volumes = Edge::tank1.volume + Edge::tank2.volume: accepted: aggregation of an extensive kind -/
theorem Edge__volumes_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Edge::volumes"⟩, .ofExtensiveKind, [⟨"Edge::tank1.volume"⟩, ⟨"Edge::tank2.volume"⟩]⟩
      = .aggregation := by decide

/-- Edge::withPlain = Edge::tank1.volume + Edge::plainTank.volume: cannot adjudicate: Edge::tank1 is not an individual; Edge::plainTank is not an individual -/
theorem Edge__withPlain_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Edge::withPlain"⟩, .other, [⟨"Edge::tank1.volume"⟩, ⟨"Edge::plainTank.volume"⟩]⟩
      = .cannotAdjudicate [.notIndividual ⟨"Edge::tank1"⟩, .notIndividual ⟨"Edge::plainTank"⟩] := by decide

/-- Edge::crated = Edge::crate1.tank.volume + Edge::crate2.tank.volume: accepted: aggregation of an extensive kind -/
theorem Edge__crated_bearers :
    SameSystem.check bearerSystems bearerSites bearerLinks ⟨⟨"Edge::crated"⟩, .ofExtensiveKind, [⟨"Edge::crate1.tank.volume"⟩, ⟨"Edge::crate2.tank.volume"⟩]⟩
      = .aggregation := by decide

end ObservatoryBearers

end Blanket
