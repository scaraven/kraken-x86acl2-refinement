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
import KrakenRefinement.Ext.Lift.Kinds
import KrakenRefinement.Ext.Lift.Step1
import KrakenRefinement.Ext.Lift.Check
import KrakenRefinement.Ext.Lift.Headline
import KrakenRefinement.Model.Forms.Unary2.Neg
import KrakenRefinement.Model.Forms.Unary2.Dec
import KrakenRefinement.Model.Forms.Unary2.Mul
import KrakenRefinement.Sim.Forms.Unary2.Common
import KrakenRefinement.Sim.Forms.Unary2.Neg
import KrakenRefinement.Sim.Forms.Unary2.Dec
import KrakenRefinement.Sim.Forms.Unary2.Mul
import KrakenRefinement.Sim.Forms.Unary2
import KrakenRefinement.Sim.Forms.Unary2.Classify
import KrakenRefinement.Sim.Forms.Unary2.Sound
import KrakenRefinement.Ext.Unary2
import KrakenRefinement.Ext.Unary2Witness
