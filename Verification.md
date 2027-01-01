# Verification guide

Lean 4.36.0 and Mathlib v4.36.0. Start in the repository root.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true CurrentResults.lean
```

The default build includes the ManuscriptResults target. To check the main
results independently after building, run the last command. It imports the
proofs together and prints their axiom dependencies. The expected dependencies
are subsets of `propext`, `Classical.choice` and `Quot.sound`. For statements
and definitions, use `#check` and `#print` after importing the relevant module.
Additional focused audits include [AuditDirectTerm](AuditDirectTerm.lean),
[Audit51](Audit51.lean), [Audit52](Audit52.lean) and
[DelayReversalAudit](DelayReversalAudit.lean).

## Reading the formal statements

The signed plant in positive feedback is H. The alternative negative feedback
notation uses G = −H. In DirectTerm, h denotes the strictly proper part and D
the direct term. The stability gain is from the additive disturbance to the
nonlinear output. GainSq uses squared gain. ClassK includes the origin.
The IO and grid proofs use the unit-slope normalisation. The reduced slope
k/(1−kD) multiplies h there. In the state-space bridge, G is a Lean record
for the signed strictly proper realisation and G.b = 1/k − D.
State-space tests use an invertible coordinate change. Only the signed KYP
step fixes the window and multiplier. Positive storage is an existence result.

The result numbers below follow the current numbering. Some older Lean names
refer to earlier numbering. In particular theorem6_full proves the matching
grid result, and proposition8_bounds concerns the periodic residual.

| Result | Lean declarations and scope |
| --- | --- |
| 3.1. Eliminate direct feedthrough | [DirectTerm](DirectTerm.lean) — sharp, classEquiv, graph_invariant, same_responses and elimination. The margin 1−kD > 0 is exact for the whole class. |
| 3.2. Three stability notions | [ProperCOP](ProperCOP.lean) — stability_cycle. This uses [EnergyBridge](EnergyBridge.lean) for the strictly proper part. |
| Lemma 1. Finite records | [OZF](InputOutput/DiscreteTime/OZF.lean) — common, ordered, reconstruct, interp_slope, interp_eq and full_iff. |
| Theorem 2. Frequency characterisation | [ProperCharacterisation](ProperCharacterisation.lean) — pointwise_delay, delay_iff and proper_characterisation. The circle test is pointwise and the window has positive length. |
| 5.1. Scalar inequality | [ScalarPhase](ScalarPhase.lean) — diagonal_psd, expansion, laurent, phase_test and proposition_5_1. [PhaseWitness](PhaseWitness.lean) gives an exact two-sample witness with cross symbol 3 + z⁻¹. |
| 5.2. Effective phase | [EffectivePhase](EffectivePhase.lean) — proposition_5_2 assuming anchored validity, a positive DC parameter, strict DC separation and p ≥ 3. Both discriminant cases are included. [PhasePlot](PhasePlot.lean) checks the scalar translation, fixed angular test and compactness implication. |
| 2A and 2B. State space | [AndreyKYP](AndreyKYP.lean) — fixed_kyp and theorem2_kyp. [Theorem2LMI](Theorem2LMI.lean) — theorem2_state_space. The final bridge in proper_characterisation uses a Schur realisation. |
| Theorem 3. Compact alternative | [Theorem3](Theorem3.lean) — theorem3. [DelayProjection](DelayProjection.lean) — delay_atom_bound counts spectral and graph atoms together. |
| Theorem 4 and Corollary 4.1. Matching grid | [Theorem6](StabilityProofs/Theorem6.lean) — theorem6_full. [DelayReversal](DelayReversal.lean) — delay_periodic for N ≥ p. [DualHierarchy](DualHierarchy.lean) — slopes_stabilise. A nonzero solution can have smaller fundamental period dividing p. |
| Starting a periodic record from rest | [StateTrigger](StateTrigger.lean) — periodic_iff, invertible, circ and trigger. The last theorem takes the periodic state boundary and sample equations as hypotheses. [RationalStartup](RationalStartup.lean) treats a polynomial recurrence. |
| Corollary 5 and Appendix A | [Proposition8](StabilityProofs/Proposition8.lean) — bounds, limit and stability criterion. [GainEndpoint](GainEndpoint.lean) — reciprocal_lipschitz, endpoint_witness and gain_blowup. [CertificateSearch](CertificateSearch.lean) — semidecision for data satisfying FiniteCOP.Model. |
| Theorem 6. Reconstruction | [Theorem6Explicit](Theorem6Explicit.lean) — grid_iff_lp and Recovered.affine. Multi.Explicit.graph_iff_interval, construct and destabilising cover translation and recovery. |
| Corollary 6.1. Single frequency | [SCComparison](SCComparison.lean) — sharp and recover. [SCMargins](SCMargins.lean) includes DC, Nyquist and comparison. |
| B.1. All finite lifts | [LiftPropositionB1](LiftPropositionB1.lean) — all_lifts and physical_witness. Also see LiftCOP.fixed_iff and allowed_iff_gradient. |
| Proposition 7. Minimum dimension | [Proposition7](Proposition7.lean) — Dim.prescribed, grid_endpoints and minimum_on_grid. [PeriodFive](PeriodFive.lean) — Dim.Five.minimum_dimension. |
| Proposition 8. Shorter windows | [DelayProjection](DelayProjection.lean) — delay_projection and DelayCP.retain preserve the number of atoms, frequencies and weights. |

## Numerical scope

[CurrentResults](CurrentResults.lean) also checks Andrey.exact_margin,
Multi.M5_bracket (periods through 5), Multi.M10_sharp (periods through 10),
and the exact period and dead-zone witness of Multi.Tighter37. The last
witness is an upper bound. No global optimality over all periods follows
from the two finite searches. The implication in Multi.improvement takes
the single-frequency lower bounds as hypotheses.

These statements do not certify every decimal or every intermediate estimate.
The four-sample plant example, numerical FIR and COP lower certificates,
single-frequency numerical bounds, figures, rounded state values and solver
histories are separate from the Lean axiom audit. The two-sample witness above
establishes the claim about the cross symbol independently of those computations.
