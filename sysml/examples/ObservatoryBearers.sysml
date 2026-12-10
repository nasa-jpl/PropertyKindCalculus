// The bearer of a quantity, on two observatories: which formulas relate quantities of one
// system, which mix two, and which the model does not say enough to adjudicate. The acceptance
// cases of the same-system rule; `ObservatoryBearers.bearers.txt` is what PKC's Lean check
// reports for them.
package ObservatoryBearers {
	private import ScalarValues::*;
	private import PKC::*;
	private import PKC::Kinds::*;
	private import PKC::Modules::*;

	#kind mass {
		:>> id default = "mass"; :>> scale default = ScaleType::ratio;
		attribute dimM :> dimension { :>> base default = "mass"; :>> num default = 1; }
		@Source { decl = "PropertyKindCalculus.Iso80000.Part4.mass"; }
	}
	#kind detectorGain { :>> id default = "detector gain"; :>> scale default = ScaleType::ratio; }
	#kind rawSignal { :>> id default = "raw signal"; :>> scale default = ScaleType::ratio; }
	#kind collectedCharge { :>> id default = "collected charge"; :>> scale default = ScaleType::ratio; }

	part def Subsystem { attribute mass : Real; }

	// A detector's counts leave it on a port: a directed feature, so not presumed its owner's.
	port def CountsPort { out attribute counts : Real; }

	calc def Signal { in counts : Real; in gain : Real; return : Real = counts * gain; }
	calc def MassMargin { in limit : Real; in total : Real; return : Real = limit - total; }

	// Each port names the model feature it types (`value`), not only a node.
	#module observing : Module {
		:>> name = "observing";
		port counts : KindPort { :>> node = "Signal.counts"; :>> kind = rawSignal; :>> dir = PortDir::input; ref :>> value ::> Signal::counts; }
		port signalGain : KindPort { :>> node = "Signal.gain"; :>> kind = detectorGain; :>> dir = PortDir::input; ref :>> value ::> Signal::gain; }
		port signal : KindPort { :>> node = "Signal.result"; :>> kind = collectedCharge; :>> dir = PortDir::output; }
		port limit : KindPort { :>> node = "MassMargin.limit"; :>> kind = mass; :>> dir = PortDir::input; ref :>> value ::> MassMargin::limit; }
		port total : KindPort { :>> node = "MassMargin.total"; :>> kind = mass; :>> dir = PortDir::input; ref :>> value ::> MassMargin::total; }
		port margin : KindPort { :>> node = "MassMargin.result"; :>> kind = mass; :>> dir = PortDir::output; }
		port subsystemMass : KindPort { :>> node = "Subsystem.mass"; :>> kind = mass; :>> dir = PortDir::input; ref :>> value ::> Subsystem::mass; }
		// Mass adds over the parts of a system, and over systems; a gain is of one detector.
		attribute massClass :> aggregations { :>> node = "Subsystem.mass"; :>> 'class' = AggregationKind::extensive; }
		attribute gainClass :> aggregations { :>> node = "Signal.gain"; :>> 'class' = AggregationKind::intensive; }
		:>> exits = ("Signal.result", "MassMargin.result");
	}

	individual part def NorthTelescope;
	individual part def NorthObservatory;
	individual part def SouthTelescope;
	individual part def SouthObservatory;

	individual part telescope : NorthTelescope {
		part primaryMirror : Subsystem { attribute :>> mass = 10.0; }
		part instrumentCluster : Subsystem { attribute :>> mass = 4.5; }
		part mountControl : Subsystem { attribute :>> mass = 15.0; }
	}
	individual part observatory : NorthObservatory {
		attribute massLimit : Real = 30.0;
		attribute detectorGain : Real = 1.0;
		attribute rawCounts : Real = 40000.0;
	}
	individual part southTelescope : SouthTelescope {
		part primaryMirror : Subsystem { attribute :>> mass = 12.0; }
		part instrumentCluster : Subsystem { attribute :>> mass = 6.5; }
		part mountControl : Subsystem { attribute :>> mass = 15.0; }
	}
	individual part southObservatory : SouthObservatory {
		attribute massLimit : Real = 32.0;
		attribute detectorGain : Real = 2.5;
		attribute rawCounts : Real = 40000.0;
	}

	// An observatory and its telescope are one system: stated, under a sort, not derived.
	#composite part northSystem : Composite { :>> sort = "observatory"; ref :>> whole ::> observatory; ref p :> parts ::> telescope; }
	#composite part southSystem : Composite { :>> sort = "observatory"; ref :>> whole ::> southObservatory; ref p :> parts ::> southTelescope; }

	// The same parts, not individuals: nothing says whether they are of one system.
	part plainNorth { attribute detectorGain : Real = 1.0; }
	part plainSouth {
		attribute detectorGain : Real = 2.5;
		attribute rawCounts : Real = 40000.0;
	}

	package Cases {
		// 1. counts and gain of one observatory.
		attribute southCharge : Real = Signal(southObservatory.rawCounts, southObservatory.detectorGain);
		// 2. counts of one observatory, gain of the other.
		attribute mixedCharge : Real = Signal(southObservatory.rawCounts, observatory.detectorGain);
		// 3. a limit of an observatory, the masses of its telescope.
		attribute southMargin : Real = MassMargin(southObservatory.massLimit,
			southTelescope.primaryMirror.mass + southTelescope.instrumentCluster.mass + southTelescope.mountControl.mass);
		// 4. a limit of one observatory, the masses of the other's telescope.
		attribute mixedMargin : Real = MassMargin(southObservatory.massLimit,
			telescope.primaryMirror.mass + telescope.instrumentCluster.mass + telescope.mountControl.mass);
		// 5. the mass of both telescopes: mass is extensive.
		attribute bothMass : Real = telescope.primaryMirror.mass + telescope.instrumentCluster.mass + telescope.mountControl.mass
			+ southTelescope.primaryMirror.mass + southTelescope.instrumentCluster.mass + southTelescope.mountControl.mass;
		// 6. the mixed formula of case 2 over parts that are not individuals.
		attribute plainMixedCharge : Real = Signal(plainSouth.rawCounts, plainNorth.detectorGain);
		// Through one usage the bearer is the same, individuals or not.
		attribute plainCharge : Real = Signal(plainSouth.rawCounts, plainSouth.detectorGain);
	}

	// Quantities that cross an interface.
	package Crossing {
		individual part def SouthDetector;
		individual part def SouthProcessor;
		individual part def NorthProcessor;
		individual part detector : SouthDetector {
			attribute gain : Real = 2.5;
			attribute measured : Real = 40000.0;
			port readout : CountsPort;
			bind readout.counts = measured;
		}
		individual part processor : SouthProcessor {
			attribute gain : Real = 2.5;
			port feed : ~CountsPort;
			attribute received : Real;
		}
		individual part northProcessor : NorthProcessor {
			attribute gain : Real = 1.0;
			port feed : ~CountsPort;
			port spare : ~CountsPort;
			port labelled : ~CountsPort;
			attribute received : Real;
		}
		// The counts flow from the detector to both processors, and keep the detector as bearer.
		flow detector.readout.counts to processor.feed.counts;
		// A flow into a plain attribute: its payload is still the detector's.
		flow detector.readout.counts to northProcessor.received;
		interface detector.readout to northProcessor.feed;
		#composite part southChain : Composite { :>> sort = "detector chain"; ref :>> whole ::> detector; ref p :> parts ::> processor; }

		#module labelling : Module {
			:>> name = "labelling";
			// A crossing quantity whose bearer the model states.
			port labelledCounts : KindPort { :>> node = "labelled.counts"; :>> kind = rawSignal; :>> dir = PortDir::input;
				ref :>> value ::> northProcessor.labelled.counts; ref :>> bearer ::> detector; }
		}

		// Propagated by the flow: the detector's counts, with the gain of a part of its system.
		attribute flowed : Real = Signal(processor.feed.counts, processor.gain);
		// Propagated by the connection: the detector's counts, with another system's gain.
		attribute connected : Real = Signal(northProcessor.feed.counts, northProcessor.gain);
		// Propagated by the flow into an attribute: not the receiver's for having arrived.
		attribute receivedCharge : Real = Signal(northProcessor.received, northProcessor.gain);
		// Nothing reaches this port, and nothing states its bearer.
		attribute dangling : Real = Signal(northProcessor.spare.counts, northProcessor.gain);
		// The bearer stated on the port: the detector's counts with the detector's gain.
		attribute stated : Real = Signal(northProcessor.labelled.counts, detector.gain);
	}

	// Parts and features a usage only inherits from its definition.
	package Nested {
		individual part def SensorUnit;
		part def Rack {
			individual part sensor : SensorUnit { attribute reading : Real = 40000.0; attribute gain : Real = 2.5; }
			part shelf { attribute weight : Real = 3.0; }
		}
		part rack1 : Rack;
		part rack2 : Rack;
		// A definition that contains itself: no part of it is listed that the model does not refer to.
		part def Tree {
			individual part leaf : SensorUnit { attribute reading : Real = 40000.0; attribute gain : Real = 2.5; }
			part left : Tree;
			part right : Tree;
		}
		part tree : Tree;

		#module racks : Module {
			:>> name = "racks";
			// A feature named where its definition declares it types it in every rack.
			port shelfWeight : KindPort { :>> node = "Rack.shelf.weight"; :>> kind = mass; :>> dir = PortDir::input; ref :>> value ::> Rack::shelf::weight; }
			attribute weightClass :> aggregations { :>> node = "Rack.shelf.weight"; :>> 'class' = AggregationKind::extensive; }
		}

		// A total over two racks: the port on the definition's feature classes both operands.
		attribute weights : Real = rack1.shelf.weight + rack2.shelf.weight;
		// Two racks' sensors are two individuals, though one declaration gives both.
		attribute crossed : Real = Signal(rack1.sensor.reading, rack2.sensor.gain);
		attribute own : Real = Signal(rack1.sensor.reading, rack1.sensor.gain);
		// Reached through a definition that contains itself, as deep as the formula goes.
		attribute deep : Real = Signal(tree.left.left.leaf.reading, tree.right.leaf.gain);
	}

	// What a feature is by specialization, redefinition or binding.
	package Edge {
		// A port definition directs across what the definition it specializes does.
		port def RelayPort :> CountsPort;
		individual part def Source;
		individual part def Sink;
		individual part source : Source { attribute gain : Real = 2.5; attribute measured : Real = 40000.0; port readout : RelayPort; bind readout.counts = measured; }
		individual part sink : Sink { attribute gain : Real = 1.0; port feed : ~RelayPort; }
		interface source.readout to sink.feed;
		attribute relayed : Real = Signal(sink.feed.counts, sink.gain);
		// A feature of no part has the bearer of the feature it is bound to.
		attribute loose : Real;
		bind loose = source.gain;
		attribute bound : Real = Signal(source.measured, loose);
		// A port that types a redefinition in a definition types it, not the feature it redefines.
		part def Tank { attribute volume : Real; }
		part def BigTank :> Tank { attribute :>> volume = 5.0; }
		part tank1 : BigTank;
		part tank2 : BigTank;
		#module tanks : Module {
			:>> name = "tanks";
			port volume : KindPort { :>> node = "BigTank.volume"; :>> kind = mass; :>> dir = PortDir::input; ref :>> value ::> BigTank::volume; }
			attribute volumeClass :> aggregations { :>> node = "BigTank.volume"; :>> 'class' = AggregationKind::extensive; }
		}
		attribute volumes : Real = tank1.volume + tank2.volume;
		part plainTank : Tank;
		attribute withPlain : Real = tank1.volume + plainTank.volume;
		// A redefinition in a part a definition nests is typed in every usage of the definition.
		part def Crate { part tank : Tank { attribute :>> volume = 2.0; } }
		part crate1 : Crate;
		part crate2 : Crate;
		#module crates : Module {
			:>> name = "crates";
			port volume : KindPort { :>> node = "Crate.tank.volume"; :>> kind = mass; :>> dir = PortDir::input; ref :>> value ::> Crate::tank::volume; }
			attribute volumeClass :> aggregations { :>> node = "Crate.tank.volume"; :>> 'class' = AggregationKind::extensive; }
		}
		attribute crated : Real = crate1.tank.volume + crate2.tank.volume;
	}
}
