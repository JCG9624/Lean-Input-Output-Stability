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
