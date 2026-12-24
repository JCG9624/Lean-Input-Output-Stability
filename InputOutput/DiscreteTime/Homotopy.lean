module
public import InputOutput.DiscreteTime.Energy
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuation for a finite-gain loop H = G ∘ Δ
The grid is clamped at M so that well-posedness is only needed up to the endpoint.
Both k and d below are squared gains. -/
@[expose] public section
namespace DiscreteIQC
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def residual (H : Signal X → Signal X) (t : ℝ) (x : Signal X) : Signal X :=
  fun i => x i - t • H x i

theorem adjacent (H : Signal X → Signal X) (x : Signal X) (t h : ℝ) (N : ℕ) :
    en (energy X) (residual H t x) N ≤
      2 * en (energy X) (residual H (t+h) x) N +
      2 * h^2 * en (energy X) (H x) N := by
  induction N with
  | zero => simp [en]
  | succ n ih =>
    rw [en, en, en]
    have he : residual H t x n = residual H (t+h) x n + h • H x n := by
      simp [residual, add_smul, ← sub_sub]
    have ht := norm_add_le (residual H (t+h) x n) (h • H x n)
    rw [← he, norm_smul, Real.norm_eq_abs] at ht
    have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
    have hb := sq_nonneg (‖residual H (t+h) x n‖ - |h| * ‖H x n‖)
    have aux : ‖residual H t x n‖ ^ 2 ≤ 2 * ‖residual H (t+h) x n‖ ^ 2 +
        2 * h ^ 2 * ‖H x n‖ ^ 2 := by
      rw [← sq_abs h]
      linarith
    simp only [energy] at ih ⊢
    linarith

noncomputable def grid (M i : ℕ) : ℝ := (min i M : ℕ) * (M : ℝ)⁻¹

theorem homotopy (H : Signal X → Signal X) {d k : ℝ}
    (gain : GainSq H d) (hk : 0 ≤ k) (M : ℕ) (hm : 0 < M)
    (mesh : 4 * k * ((M : ℝ)⁻¹)^2 * d ≤ 1)
    (p : ∀ i, WellPosed (residual H (grid M i)))
    (est : ∀ i, i ≤ M → Estimate (energy X) (residual H (grid M i)) (k * ·)) :
    Preserves (energy X) (p M).solve ∧
    PrefixBound (energy X) (residual H 1) (k * ·) := by
  have hoff : grid M M = 1 := by
    have hn : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp [grid, hn]
  rw [← hoff]
  apply continuation_of_energy_comparison (energy X) M (fun i => residual H (grid M i))
    p (by intro x; funext n; simp [residual, grid]) (k * ·) (4*k * ·)
    (fun _ _ h => mul_le_mul_of_nonneg_left h (by linarith))
    (fun _ _ h => add_le_add h h) (fun _ _ h => le_of_add_le_add_right h) est
  intro i hi x N
  have hg : grid M (i+1) = grid M i + (M : ℝ)⁻¹ := by
    unfold grid
    rw [Nat.min_eq_left hi, Nat.min_eq_left hi.le, Nat.cast_succ]
    ring
  rw [hg]
  have h0 : 0 ≤ en (energy X) x N := en_mono (energy X) x (Nat.zero_le N)
  have h1 := mul_le_mul_of_nonneg_left (adjacent H x (grid M i) (M : ℝ)⁻¹ N) hk
  have h2 := mul_le_mul_of_nonneg_left (gain.2 x N)
    (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) hk) (sq_nonneg ((M : ℝ)⁻¹)))
  have h3 := mul_le_mul_of_nonneg_right mesh h0
  linarith

/-- Uniform separation and well-posedness on the unit interval imply the
endpoint gain bound. No incremental gain assumption is used. -/
theorem endpoint (H : Signal X → Signal X) {d k : ℝ}
    (gain : GainSq H d) (hk : 0 ≤ k)
    (wp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → WellPosed (residual H t))
    (est : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Estimate (energy X) (residual H t) (k * ·)) :
    GainSq (wp 1 zero_le_one le_rfl).solve k := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max (4*k*d) 1)
  have hlarge := lt_of_le_of_lt (le_max_left _ _) hM
  have hone := lt_of_le_of_lt (le_max_right _ _) hM
  have pos : (0 : ℝ) < M := lt_trans zero_lt_one hone
  have hm : 0 < M := Nat.cast_pos.mp pos
  have mesh : 4 * k * ((M : ℝ)⁻¹)^2 * d ≤ 1 := by
    rw [inv_pow, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (pow_pos pos 2)]
    nlinarith
  have mem (i : ℕ) : 0 ≤ grid M i ∧ grid M i ≤ 1 := by
    unfold grid
    rw [← div_eq_mul_inv]
    exact ⟨div_nonneg (Nat.cast_nonneg _) pos.le,
      (div_le_one pos).mpr (Nat.cast_le.mpr (Nat.min_le_right _ _))⟩
  have hb := (homotopy H gain hk M hm mesh
    (fun i => wp _ (mem i).1 (mem i).2)
    (fun i _ => est _ (mem i).1 (mem i).2)).2
  refine ⟨hk, fun u N => ?_⟩
  have he := hb ((wp 1 zero_le_one le_rfl).solve u) N
  rw [(wp 1 zero_le_one le_rfl).right] at he
  exact he

end DiscreteIQC
