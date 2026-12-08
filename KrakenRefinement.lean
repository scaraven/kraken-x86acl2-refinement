/-
kraken-refinement: Kraken's x86-64 semantics (spec under test) and the regenerated x86isa
model (Sail -> Lean) on one toolchain, so that one theorem can mention both.
-/
import KrakenRefinement.Imports
import KrakenRefinement.Smoke
import KrakenRefinement.Statement
import KrakenRefinement.Glue
import KrakenRefinement.Encoder
import KrakenRefinement.Encoder.Hints
import KrakenRefinement.Model
import KrakenRefinement.Exec
import KrakenRefinement.Sim
import KrakenRefinement.Programs
import KrakenRefinement.Headline
import KrakenRefinement.Headline.Witness
import KrakenRefinement.Check
import KrakenRefinement.Headline.Lift
import KrakenRefinement.Headline990
import KrakenRefinement.Headline.Step1
import KrakenRefinement.Headline990.Step1
import KrakenRefinement.Ext.Mono
import KrakenRefinement.Ext.Set
import KrakenRefinement.HeadlineExt
import KrakenRefinement.Model.Forms.Shift2.Grp2
import KrakenRefinement.Model.Forms.Shift2.Spec64
import KrakenRefinement.Model.Forms.Shift2.Spec32
import KrakenRefinement.Model.Forms.Shift2.ShxdSpec
import KrakenRefinement.Model.Forms.Shift2.Shxd
import KrakenRefinement.Sim.Forms.Shift2.Enc
import KrakenRefinement.Sim.Forms.Shift2.Start
import KrakenRefinement.Sim.Forms.Shift2.Kraken64
import KrakenRefinement.Sim.Forms.Shift2.Sim64
import KrakenRefinement.Sim.Forms.Shift2.Forms64
import KrakenRefinement.Sim.Forms.Shift2.Shxd64
import KrakenRefinement.Sim.Forms.Shift2.Kraken32
import KrakenRefinement.Sim.Forms.Shift2.Sim32
import KrakenRefinement.Sim.Forms.Shift2.Forms32
import KrakenRefinement.Sim.Forms.Shift2
import KrakenRefinement.Sim.Forms.Shift2.Classify
import KrakenRefinement.Sim.Forms.Shift2.Sound
import KrakenRefinement.Ext.Shift2
import KrakenRefinement.Ext.Shift2Witness
