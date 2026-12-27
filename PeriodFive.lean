import FiveScalar
import FiveWitness
noncomputable section
namespace Dim.Five
open Matrix Finset DiscreteIQC DiscreteIQC.IO

theorem threshold (d : ℕ) : Realises C (10/21) d ↔ 2 ≤ d := by
  rw [proposition7 (by norm_num : (0:ℝ) < 10/21)]
  change Test T d ↔ _
  constructor
  · rintro ⟨W,b,r⟩
    by_contra! u
    exact no_scalar ⟨W,b,by omega⟩
  · intro l
    obtain ⟨W,b,r⟩ := two
    exact ⟨W,b,r.trans l⟩

theorem minimum_dimension : IsLeast {d : ℕ | Realises C (10/21) d} 2 :=
  ⟨(threshold 2).mpr le_rfl,fun d u => (threshold d).mp u⟩

theorem lower (U : Sq 5) (u : Feasible T U) : 2 ≤ U.rank := by
  by_contra! bad
  exact no_scalar ⟨U,u,by omega⟩

def W₀ : Sq 5 := (29378:ℝ)⁻¹ • (Y*Yᵀ)

theorem certificate : Feasible T W₀ ∧ W₀.rank = 2 := by
  let r := (29378:ℝ)⁻¹
  have hr : 0 < r := by unfold r;norm_num
  have ps : (Y*Yᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Y
  have f : Feasible T W₀ := by
    refine ⟨ps.smul hr.le,?_,?_⟩
    · rw [W₀,trace_smul,smul_eq_mul,energy];norm_num
    · intro σ
      have eq (A : Sq 5) (i j) : border (r • A) i j = r*border A i j := by
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp [border]
      change 0 ≤ B T (r • (Y*Yᵀ)) σ
      simpa only [B,Matrix.mul_smul,eq,mul_sum,mul_sub] using mul_nonneg hr.le (all_perms σ)
  refine ⟨f,le_antisymm ?_ (lower W₀ f)⟩
  rw [W₀,← Matrix.smul_mul]
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (r • Y))

theorem minimum_rank : IsLeast {n : ℕ | ∃ W, Feasible T W ∧ W.rank = n} 2 := by
  refine ⟨⟨W₀,certificate⟩,?_⟩
  rintro n ⟨U,u,rfl⟩
  exact lower U u

end Dim.Five
