import InputOutput
open DiscreteIQC
#print axioms finiteEnergy_iff
#print axioms GainSq.comp
#print axioms endpoint

example (x : Signal ℝ) : FiniteEnergy (energy ℝ) x ↔
    Summable (fun n => ‖x n‖ ^ 2) := finiteEnergy_iff x

example : GainSq (id : Signal ℝ → Signal ℝ) 1 :=
  ⟨zero_le_one, fun x N => by simp⟩

#print axioms quadratic_separator
#print axioms uniform_estimate
#print axioms reduced_iqc

#print axioms eliminate_e
#print axioms restore_e
#print axioms feedback_iqc

#print axioms dtft_series
#print axioms DiscreteIQC.parseval
#print axioms pullback_integral
#print axioms pullback_symmetric
#print axioms graph_bound
#print axioms classical_iqc

open MeasureTheory in
example (x : Seq₂ ℝ) :
    (∫ ω, ‖dtft Complex.ofRealLI x ω‖^2 ∂DiscreteIQC.μ) = ‖x‖^2 :=
  DiscreteIQC.parseval Complex.ofRealLI x

#print axioms delay_causal
#print axioms delay_gain
#print axioms delay_norm
#print axioms phase_exp
#print axioms phase_quarter
#print axioms dtft_delay
#print axioms delay_represents

example : Represents Complex.ofRealLI Complex.ofRealLI (delay_gain ℝ) (delayResponse ℂ) :=
  delay_represents Complex.ofRealLI

#print axioms shift_apply
#print axioms shift_norm
#print axioms shift_represents
#print axioms fir_apply
#print axioms fir_gain
#print axioms matrixResponse_apply
#print axioms matrixFIR_represents
#print axioms matrixFIR_iqc

-- Three inputs, two outputs, a direct term and a delayed term.
example (A : ℕ → Coeff 2 3) :
    Represents (embed 2) (embed 3) (matrixFIR_gain {0, 2} A) (matrixResponse {0, 2} A) :=
  matrixFIR_represents _ _

example (A : ℕ → Coeff 2 3) (x : Signal (RVec 3)) :
    matrixFIR {0, 2} A x 1 = realTap (A 0) (x 1) := by
  simp [matrixFIR, fir_apply]

example (A : ℕ → Coeff 2 3) (x : Signal (RVec 3)) :
    matrixFIR {0, 2} A x 3 = realTap (A 0) (x 3) + realTap (A 2) (x 1) := by
  simp [matrixFIR, fir_apply]

#print axioms gain_of_global_bound
#print axioms linear_gain_causal
#print axioms lti_represents
#print axioms lti_iqc
#print axioms convolution_gain
#print axioms seriesResponse_hasSum
#print axioms convolution_represents
#print axioms convolution_iqc

example (G : Signal (RVec 3) →ₗ[ℝ] Signal (RVec 2)) {a : ℝ}
    (hg : GainSq G a) (ti : TimeInvariant G) :
    Represents (embed 2) (embed 3) hg (response hg) :=
  lti_represents hg ti

example (A : ℕ → Coeff 2 3) (ha : Summable (fun n => ‖realTap (A n)‖))
    (ω : ℝ) (z : CVec 3) :
    HasSum (fun n : ℕ => Complex.exp (-Complex.I * (ω : ℂ) * n) • complexTap (A n) z)
      (seriesResponse A (ω : Ω) z) := by
  simpa only [phase_pow] using seriesResponse_hasSum A ha (ω : Ω) z

#print axioms response_bound
#print axioms represents_unique
#print axioms norm_le_of_response_bound
#print axioms gain_iff_response_bound
#print axioms hInfNorm_eq
#print axioms lti_hInfNorm
#print axioms convolution_hInfNorm
#print axioms gainSq_iff_hInfNorm_le

-- A frequency response supplied independently of the impulse construction.
example : hInfNorm (delayResponse (CVec 2)) = 1 := by
  have ti : TimeInvariant (delay (RVec 2)) := fun _ => rfl
  rw [hInfNorm_eq (delay_gain (RVec 2)) ti (delay_represents (embed 2))]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    exact (delay_norm w).le
  · let w := impulse 0 (unitVec (0 : Fin 2))
    have hw : ‖w‖ = 1 := by simp [w,impulse,unitVec,lp.norm_single]
    have h := (onEnergy (delay_gain (RVec 2))).le_opNorm w
    change ‖(delay_gain (RVec 2)).restrict₂ w‖ ≤ _ at h
    rwa [delay_norm,hw,mul_one] at h

example (A : ℕ → Coeff 2 3) (ha : Summable (fun n => ‖realTap (A n)‖))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    GainSq (convolution A) (γ^2) ↔ hInfNorm (seriesResponse A) ≤ γ :=
  gainSq_iff_hInfNorm_le _ (convolution_ti A) (convolution_represents A ha) hγ

#print axioms OZF.valid_iff_graph
#print axioms OZF.ozf_iff
#print axioms OZF.full_iff
#print axioms OZF.ozf_cop_iff
#print axioms OZF.Example.certificate
#print axioms OZF.Example.beyond
#print axioms OZF.hard
#print axioms OZF.soft
#print axioms OZF.cop_frequency
#print axioms OZF.ozf_scalar
#print axioms OZF.hard_prefix
#print axioms Converse.prefix_iff
#print axioms Converse.converse
#print axioms Converse.free_plant
#print axioms Converse.sufficient
#print axioms Converse.robust_iff
#print axioms Converse.one_window_iff
#print axioms Converse.Example.stable
#print axioms Converse.Example.robust
#print axioms Converse.contractive_iff
#print DiscreteIQC.Converse.Schur
#check DiscreteIQC.Converse.schur_iff
#print axioms DiscreteIQC.Converse.power_of_schur
#print axioms DiscreteIQC.Converse.power_iff
#print axioms DiscreteIQC.Converse.schur_iff
#check DiscreteIQC.IO.physical_iff
#print axioms DiscreteIQC.IO.prefix_iff
#print axioms DiscreteIQC.IO.boundary_identity
#print axioms DiscreteIQC.IO.necessity
#print axioms DiscreteIQC.IO.convolution_iff
#print axioms DiscreteIQC.IO.physical_iff
