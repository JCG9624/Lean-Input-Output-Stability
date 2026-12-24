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
