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
