import ScalarPhase

/-! A two-sample analytical witness for the final assertion of Proposition 5.1.
For H = 0 and k = 1 we have F = 1. The full form is
(y₀ + x₁)² + 6 y₀ x₀. Its cross symbol is 3 + z⁻¹. -/
noncomputable section
namespace DiscreteIQC.Phase51
open Real Finset OZF Phase52
open scoped ComplexConjugate

def A₂ : Mat 2 := !![1,0;0,0]
def B₂ : Mat 2 := !![3,1;0,0]
def C₂ : Mat 2 := !![0,0;0,1]

theorem example_certificate :
    Certificate (Matrix.fromBlocks A₂ B₂ B₂.transpose C₂) := by
  apply (full_iff _).mp
  intro y x h
  have z := h (Fin.succ (0 : Fin 2)) 0
  simp only [anchor_zero,anchor_succ,sub_zero] at z
  rw [block_value]
  simp [cross,Fin.sum_univ_two,A₂,B₂,C₂]
  nlinarith [sq_nonneg (y 0 + x 1)]

theorem example_symbol (ω : ℝ) :
    Phase52.symbol B₂ ω = 3 + (cis ω)^(-1:ℤ) := by
  simp [Phase52.symbol,B₂,Fin.sum_univ_two,tap_z]

theorem example_separation (ω : ℝ) :
    density (Matrix.fromBlocks A₂ B₂ B₂.transpose C₂) (plantVector 2 ω 1) ≤ -2 := by
  have z : Phase52.tap ω (0 : Fin 2) = 1 := by simp [Phase52.tap,cis]
  have u : ‖Phase52.tap ω (1 : Fin 2)‖ = 1 := unit_cis _
  have t := Complex.abs_re_le_norm (Phase52.tap ω (1 : Fin 2))
  rw [u] at t
  have h := (abs_le.mp t).1
  have m : starRingEnd ℂ (Phase52.tap ω (1 : Fin 2))*Phase52.tap ω (1 : Fin 2) = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,u]
    norm_num
  rw [expansion,Phase52.Q]
  simp [Phase52.symbol,A₂,B₂,C₂,Fin.sum_univ_two,z,m]
  linarith

theorem example_positive_lag :
    0 < lagCoeff B₂ 1 ∧ ¬ DHD B₂ := by
  constructor
  · norm_num [lagCoeff,Fin.sum_univ_two,B₂]
  · intro h
    have u := h.1 0 1 (by decide)
    norm_num [B₂] at u

end DiscreteIQC.Phase51
open DiscreteIQC.Phase51
#print axioms example_certificate
#print axioms example_symbol
#print axioms example_separation
#print axioms example_positive_lag
