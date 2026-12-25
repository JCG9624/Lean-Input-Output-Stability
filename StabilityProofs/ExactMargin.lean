import StabilityProofs.Storage
import StabilityProofs.Endpoint

namespace Andrey
/-- Uniform finite-prefix stability for the specified transfer function,
including the endpoint decision. -/
theorem exact_margin {κ : ℝ} (_hk : 0 ≤ κ) : Stable κ ↔ κ < 73/34 := by
  constructor
  · intro hs
    exact lt_of_not_ge fun h => endpoint h hs
  exact subcritical

def FiniteEnergy (v : Sig) := ∃ B : ℝ, ∀ N, energy v N ≤ B

/-- Even the weaker pointwise assertion for all finite-energy disturbances
has the same threshold. -/
theorem pointwise_margin {κ : ℝ} (hk : 0 ≤ κ) :
    (∀ φ, Slope κ φ → ∀ d, FiniteEnergy d → FiniteEnergy (φ ∘ solve φ d)) ↔
      κ < 73/34 := by
  constructor
  · intro hp
    by_contra! h
    obtain ⟨B,hB⟩ := hp ramp (ramp_slope h) drive ⟨_,drive_bound⟩
    obtain ⟨N,hN⟩ := output_unbounded B
    exact (not_le_of_gt hN) (hB N)
  intro h
  obtain ⟨g,hg,G⟩ := (exact_margin hk).mpr h
  rintro φ hf d ⟨B,hB⟩
  exact ⟨g*B,fun N => (G φ hf d N).trans (mul_le_mul_of_nonneg_left (hB N) hg.le)⟩

theorem supremum_margin :
    IsLUB {κ : ℝ | 0 ≤ κ ∧ Stable κ} (73/34) := by
  constructor
  · rintro κ ⟨hk,h⟩
    exact ((exact_margin hk).mp h).le
  intro b hb
  have hb0 : 0 ≤ b := hb (show (0:ℝ) ∈ {κ : ℝ | 0 ≤ κ ∧ Stable κ} from
    ⟨le_rfl,subcritical (by norm_num)⟩)
  by_contra! l
  obtain ⟨c,bc,cl⟩ := exists_between l
  exact (not_le_of_gt bc) (hb (show c ∈ {κ : ℝ | 0 ≤ κ ∧ Stable κ} from
    ⟨hb0.trans bc.le,subcritical cl⟩))

theorem decimal_stable : Stable (2147/1000) := subcritical (by norm_num)
theorem endpoint_unstable : ¬ Stable (73/34) := endpoint le_rfl
end Andrey

#print axioms Andrey.exact_margin
#print axioms Andrey.pointwise_margin
#print axioms Andrey.supremum_margin
