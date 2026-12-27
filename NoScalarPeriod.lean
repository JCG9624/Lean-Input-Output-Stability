import StabilityProofs.ExactMargin
namespace Andrey
open Finset
theorem at_test_slope : Stable (21/10) := subcritical (by norm_num)

/-- prev is the predecessor on any finite cycle. No assumption on its length. -/
theorem no_scalar_period {ι : Type} [Fintype ι] [Nonempty ι]
    (prev : ι → ι) (s : ι → ℝ) {κ : ℝ} (hk : κ < 73/34)
    {φ : ℝ → ℝ} (hf : Slope κ φ)
    (loop : ∀ i, 10*s i + 18*s (prev i) + 9*s (prev (prev i)) =
       11*φ (s (prev i)) + 6*φ (s (prev (prev i)))) : s = 0 := by
  obtain ⟨t,_,hm⟩ := exists_max_image univ (fun i => (s i)^2) univ_nonempty
  suffices z : s t = 0 by
    funext i
    have l := hm i (mem_univ i)
    rw [z] at l
    exact sq_eq_zero_iff.mp (by nlinarith)
  by_contra ne
  let u : V := fun i => if i = 9 then 0 else s (prev^[8-i.val] t)
  have h8 : u 8 = s t := rfl
  have g : Graph κ u (φ ∘ u) :=
    ⟨by simp [u],by simp [u,hf.1],fun i j => hf.inc _ _⟩
  obtain ⟨q,hq,h1,gap⟩ := uniform_gap hk
  rcases gap _ _ g (h8.symm ▸ ne : u 8 ≠ 0) with ⟨i,l⟩|⟨i,l⟩
  · have h : (u i)^2 ≤ (s t)^2 := by
      unfold u
      split
      · simpa using sq_nonneg (s t)
      · exact hm _ (mem_univ _)
    rw [h8] at l
    exact l.not_ge (le_trans (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hq.le h1.le)) h)
  · have he : err u (φ ∘ u) i = 0 := by
      apply sub_eq_zero.mpr
      fin_cases i
      · exact loop (prev^[6] t)
      · exact loop (prev^[5] t)
      · exact loop (prev^[4] t)
      · exact loop (prev^[3] t)
      · exact loop (prev^[2] t)
      · exact loop (prev^[1] t)
      · exact loop (prev^[0] t)

    rw [he,h8] at l
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (sq_nonneg (s t))]
end Andrey
