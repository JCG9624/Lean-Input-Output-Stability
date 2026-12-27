import StabilityProofs.Peak.FinitePeak

open DiscreteIQC DiscreteIQC.IO
namespace Peak
theorem scalar_energy_iff_gain {h : ℕ → ℝ} {k : ℝ}
    (hk : 0 < k) (hz : h 0 = 0) (hh : Summable fun j => ‖h j‖) :
    (∀ φ : ℝ → ℝ, φ 0 = 0 →
      (∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ k*(b-a)) →
      ∀ d, FiniteEnergy (energy ℝ) d →
      FiniteEnergy (energy ℝ) (φ ∘ solve h φ 1 d)) ↔ Physical h k :=
  (energy_iff hk hz hh).trans (absolute_iff hk hh).symm
#print axioms scalar_energy_iff_gain
#print axioms individual_iff
#check scalar_energy_iff_gain
#print DiscreteIQC.IO.Physical
end Peak
