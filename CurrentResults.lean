import ProperCharacterisation
import PhasePlot
import PhaseWitness
import DelayProjection
import StateTrigger
import LiftPropositionB1
import PeriodFive
import GainEndpoint
import CertificateSearch
import RationalStartup
import HierarchyConstruction
import SCMargins
import StabilityProofs.Tighter37
import StabilityProofs.Summary

/-! Import the individual developments together and report dependencies of
the main declarations, in the order in which the claims are used. -/
open DiscreteIQC

-- Well-posedness and all three stability notions
#print axioms DirectTerm.sharp
#print axioms DirectTerm.classEquiv
#print axioms DirectTerm.graph_invariant
#print axioms DirectTerm.same_responses
#print axioms DirectTerm.elimination
#print axioms DirectTerm.stability_cycle

-- Finite records and frequency-domain equivalence
#print axioms OZF.common
#print axioms OZF.reconstruct
#print axioms OZF.ordered
#print axioms OZF.interp_slope
#print axioms OZF.interp_eq
#print axioms OZF.full_iff
#print axioms DirectTerm.proper_iff_cop
#print axioms DirectTerm.delay_iff
#print axioms DirectTerm.proper_characterisation

-- Scalar and effective phase tests
#print axioms Phase51.proposition_5_1
#print axioms Phase51.phase_test
#print axioms Phase51.example_certificate
#print axioms Phase51.example_symbol
#print axioms Phase51.example_positive_lag
#print axioms Phase51.example_separation
#print axioms Phase52.proposition_5_2
#print axioms PhasePlot.translation
#print axioms PhasePlot.fixed_phase
#print axioms PhasePlot.uniform

-- Fixed-multiplier KYP and existential positive storage
#print axioms Converse.KYPLink.fixed_kyp
#print axioms Converse.KYPLink.theorem2_kyp
#print axioms Converse.LMI.theorem2_state_space

-- Compact duality, grid results, periodic residual and startup
#print axioms DiscreteIQC.IO.Recovery.Compact.theorem3
#print axioms DiscreteIQC.IO.Recovery.Convention.delay_alternative
#print axioms DiscreteIQC.IO.Recovery.Convention.delay_atom_bound
#print axioms DiscreteIQC.IO.Grid.theorem6_full
#print axioms DiscreteIQC.IO.Grid.upper
#print axioms DiscreteIQC.IO.Startup.grid_startup
#print axioms DiscreteIQC.IO.Recovery.Convention.delay_periodic
#print axioms DiscreteIQC.IO.Grid.slopes_stabilise
#print axioms Converse.StateTrigger.unroll_state
#print axioms Converse.StateTrigger.periodic_iff
#print axioms Converse.StateTrigger.invertible
#print axioms Converse.StateTrigger.circ
#print axioms Converse.StateTrigger.finite_drive
#print axioms Converse.StateTrigger.trigger
#print axioms DiscreteIQC.IO.Gap.proposition8_bounds
#print axioms DiscreteIQC.IO.Gap.proposition8_limit
#print axioms DiscreteIQC.IO.Gap.proposition8_stability
#print axioms DiscreteIQC.IO.Gap.reciprocal_lipschitz
#print axioms DiscreteIQC.IO.Gap.endpoint_witness
#print axioms DiscreteIQC.IO.Gap.gain_blowup
#print axioms FiniteCOP.semidecision

-- Order programmes and the single-frequency restriction
#print axioms Multi.Explicit.grid_iff_lp
#print axioms Multi.Explicit.graph_iff_interval
#print axioms Multi.Explicit.construct
#print axioms Multi.Explicit.Recovered.affine
#print axioms Multi.Explicit.destabilising
#print axioms Multi.SC.sharp
#print axioms Multi.SC.recover
#print axioms Multi.SC.comparison

-- Dimension, example certificates and projection
#print axioms LiftCOP.fixed_iff
#print axioms LiftCOP.allowed_iff_gradient
#print axioms LiftCOP.FIR.all_lifts
#print axioms LiftCOP.FIR.physical_witness
#print axioms Dim.prescribed
#print axioms Dim.grid_endpoints
#print axioms Dim.minimum_on_grid
#print axioms Dim.Five.minimum_dimension
#print axioms Andrey.exact_margin
#print axioms Multi.M5_bracket
#print axioms Multi.M10_sharp
#print axioms Multi.Tighter37.counterexample
#print axioms Multi.Tighter37.exact_period
#print axioms DiscreteIQC.IO.Recovery.Convention.DelayCP.retain
#print axioms DiscreteIQC.IO.Recovery.Convention.delay_projection
#print axioms DiscreteIQC.IO.Recovery.Convention.symbol_conj
