import LiftPotential
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace LiftCOP
open Filter Topology
open scoped RealInnerProductSpace
variable {d : ℕ} {k : ℝ} {g : E d → E d} {F : E d → ℝ}

def SmoothConvex (k : ℝ) (F : E d → ℝ) (g : E d → E d) : Prop :=
  ConvexOn ℝ Set.univ F ∧ (∀ x, HasGradientAt F (g x) x) ∧ LipschitzWith k.toNNReal g

theorem innerBound (x y : E d) : ⟪x,y⟫ ≤ ‖x‖ * ‖y‖ :=
  (le_abs_self _).trans (abs_real_inner_le_norm x y)

theorem smooth_of_weight (hk : 0 < k) (h : ∀ x y, F x + weight k g x y ≤ F y) :
    SmoothConvex k F g := by
  have support (x y) : F x + ⟪g x,y-x⟫ ≤ F y := by
    have p := h x y
    unfold weight at p
    linarith [show 0 ≤ k⁻¹ / 2 * ‖g y-g x‖^2 by positivity]
  have lip (x y) : ‖g x-g y‖ ≤ k * ‖x-y‖ := by
    have p := h x y
    have q := h y x
    unfold weight at p q
    rw [norm_sub_rev (g y),← neg_sub x y, inner_neg_right] at p
    have r := innerBound (g x-g y) (x-y)
    rw [inner_sub_left] at r
    have e : k⁻¹ * ‖g x-g y‖^2 ≤ ‖g x-g y‖ * ‖x-y‖ := by linarith
    rw [inv_mul_le_iff₀ hk] at e
    by_contra! a
    have b : 0 < ‖g x-g y‖ := lt_of_le_of_lt (by positivity) a
    nlinarith [mul_lt_mul_of_pos_left a b]
  refine ⟨⟨convex_univ,?_⟩,?_,?_⟩
  · intro x _ y _ a b ha hb hab
    let z := a • x + b • y
    have u := mul_le_mul_of_nonneg_left (support z x) ha
    have v := mul_le_mul_of_nonneg_left (support z y) hb
    have e : a * ⟪g z,x-z⟫ + b * ⟪g z,y-z⟫ = 0 := by
      rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,
        smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul,show a • x + b • y = z from rfl,
        sub_self,inner_zero_right]
    change F z ≤ a * F x + b * F y
    nlinarith [congrArg (fun c : ℝ => c * F z) hab]
  · intro x
    rw [hasGradientAt_iff_tendsto]
    have lim : Tendsto (fun y => k * ‖y-x‖) (𝓝 x) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x:=k)).mul
        ((tendsto_id (x:=𝓝 x)).sub (tendsto_const_nhds (x:=x))).norm)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun y => by dsimp; positivity) ?_
    intro y
    dsimp
    rw [abs_of_nonneg (by linarith [support x y] :
      0 ≤ F y - F x - ⟪g x,y-x⟫)]
    by_cases e : y = x
    · simp [e]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr e))]
    have a := support y x
    rw [← neg_sub y x,inner_neg_right] at a
    have b := (innerBound (g y-g x) (y-x)).trans
      (mul_le_mul_of_nonneg_right (lip y x) (norm_nonneg _))
    rw [inner_sub_left] at b
    linarith
  · rw [lipschitzWith_iff_norm_sub_le,Real.coe_toNNReal _ hk.le]
    exact lip
end LiftCOP
