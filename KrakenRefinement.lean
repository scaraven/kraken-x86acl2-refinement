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
import KrakenRefinement.Model.Forms.AluCarry.Spec
import KrakenRefinement.Model.Forms.AluCarry.Dispatch
import KrakenRefinement.Model.Forms.AluCarry.Acc
import KrakenRefinement.Sim.Forms.AluCarry.Status
import KrakenRefinement.Sim.Forms.AluCarry.RR64
import KrakenRefinement.Sim.Forms.AluCarry.RR32
import KrakenRefinement.Sim.Forms.AluCarry.RiStart
import KrakenRefinement.Sim.Forms.AluCarry.RI
import KrakenRefinement.Sim.Forms.AluCarry.RM64
import KrakenRefinement.Sim.Forms.AluCarry
import KrakenRefinement.Sim.Forms.AluCarry.Classify
import KrakenRefinement.Sim.Forms.AluCarry.Sound
import KrakenRefinement.Sim.Forms.Reg32.RR32
import KrakenRefinement.Sim.Forms.Reg32.RI
import KrakenRefinement.Sim.Forms.Reg32
import KrakenRefinement.Sim.Forms.Reg32.Classify
import KrakenRefinement.Sim.Forms.Reg32.Sound
import KrakenRefinement.Ext.E1.Embed
import KrakenRefinement.Ext.E1.Witness
