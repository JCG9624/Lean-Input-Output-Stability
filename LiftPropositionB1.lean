import LiftFIR
/-! Proposition B.1 with the usual normalized signed-lag test and the physical
    (unsquared) gain. The disturbance is the zero-state residual. -/
noncomputable section
namespace LiftCOP.FIR
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.OZF Finset
variable {h : ℕ → ℝ} {k γ : ℝ} {n : ℕ}

theorem strict_iff (hh : Summable fun i => ‖h i‖) : OZFtest h ↔ Normalized h :=
  (anchored_iff hh).trans (normalized_iff hh).symm

theorem all_lifts (hk : 0 < k) (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖) :
    GradientGain h k Set.univ ↔ Normalized (k • h) := by
  have hs : Summable fun i => ‖(k • h) i‖ := by simpa [norm_mul] using hh.mul_left ‖k‖
  exact (lifted_gradient_iff hk h0 hh).trans (strict_iff hs)

theorem physical_witness (hk : 0 < k) (hh : Summable fun i => ‖h i‖)
    (no : ¬ Normalized (k • h)) (hg : 0 < γ) (hn : 0 < n)
    (ht : γ^2 * (∑ i : Fin n, tailMass h i.val ^ 2) ≤ (n:ℝ)/2) :
    ∃ (f : MapD (2*n)) (s : Fin n → Dim.V (2*n)), Dim.Allowed k⁻¹ f ∧
      γ^2 * (∑ j, sq ((fun i => s i j) - sectionMap h n (fun i => f (s i) j))) <
      ∑ j, sq (fun i => f (s i) j) := by
  have hs : Summable fun i => ‖(k • h) i‖ := by simpa [norm_mul] using hh.mul_left ‖k‖
  have tail (i : ℕ) : tailMass (k • h) i = k * tailMass h i := by
    simp [tailMass,norm_mul,Real.norm_eq_abs,abs_of_pos hk,tsum_mul_left]
  have ht' : γ^2/k^2 * (∑ i : Fin n, tailMass (k • h) i.val ^ 2) ≤ (n:ℝ)/2 := by
    simp only [tail,mul_pow,← mul_sum,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 hk.ne')]
    exact ht
  obtain ⟨u,s,hu,b⟩ := finite_witness hs (fun a => no ((strict_iff hs).mp a))
    (by positivity : 0 < γ^2/k^2) hn ht'
  refine ⟨k • u,s,rescale hk (inv_mul_cancel₀ hk.ne') hu,?_⟩
  have e (j : Fin (2*n)) : (fun i => (k • u) (s i) j) =
      k • (fun i => u (s i) j) := rfl
  simp only [e,scale_section,scale_sq,← mul_sum]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at b
  exact b.trans_eq (mul_comm _ _)

end LiftCOP.FIR
