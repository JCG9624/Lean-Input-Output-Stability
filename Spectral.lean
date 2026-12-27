import Scalar
noncomputable section
namespace Dim
open Matrix Finset DiscreteIQC DiscreteIQC.OZF DiscreteIQC.IO DiscreteIQC.IO.Grid
open scoped Fin.NatCast ComplexConjugate Real InnerProductSpace
variable {p : ℕ} [NeZero p] {h : ℕ → ℝ} {a : ℝ}

def freq (h : ℕ → ℝ) (a : ℝ) (m : Fin p) := response h (Grid.grid m) - (a:ℂ)
def corr (h : ℕ → ℝ) (a : ℝ) (w : V p) (j : Fin p) :=
  ∑ m, w m * (χ m j * freq h a m).re
/-- Equation (21). The grid enumerates roots in reverse order. -/
def OZFdual (h : ℕ → ℝ) (a : ℝ) (p : ℕ) [NeZero p] :=
  ∃ w : V p, (∀ m, 0 ≤ w m) ∧ ∑ m, w m = 1 ∧
    0 ≤ ∑ m, w m * (freq h a m).re ∧
    ∀ j : Fin p, 0 ≤ ∑ m, w m * ((1-χ m j) * freq h a m).re

theorem corr_form : OZFdual h a p ↔ ∃ w : V p, (∀ m, 0 ≤ w m) ∧ ∑ m, w m = 1 ∧
    0 ≤ corr h a w 0 ∧ ∀ j, corr h a w j ≤ corr h a w 0 := by
  have z (w : V p) : corr h a w 0 = ∑ m, w m * (freq h a m).re := by simp [corr,χ]
  simp only [z]
  simp only [OZFdual,sub_mul,one_mul,Complex.sub_re,mul_sub,sum_sub_distrib,
    sub_nonneg,corr]

def fixOrigin (σ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (p+1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

def lagSum (A : Sq p) (j : Fin p) := ∑ i, A (i-j) i

theorem lag_bound {T W : Sq p} (hw : Feasible T W) (j : Fin p) :
    lagSum (T*W) j ≤ lagSum (T*W) 0 := by
  have b := hw.2.2 (fixOrigin (Equiv.subRight j))
  unfold B at b
  rw [Fin.sum_univ_succ] at b
  simpa [fixOrigin,lagSum,border,sum_sub_distrib] using b

theorem ft_res (hh : Summable fun j => ‖h j‖) (y : V p) (m : Fin p) :
    ft (L (plant h hh p) a *ᵥ y) m = freq h a m * ft y m := by
  rw [action,Grid.ft_sub,ft_circ hh,freq,sub_mul]
  congr 1
  simp [ft,Finset.mul_sum,mul_left_comm]

theorem spectral_sum (hh : Summable fun j => ‖h j‖) (y : V p) (j : Fin p) :
    (p:ℝ) * (∑ i, (L (plant h hh p) a *ᵥ y) (i-j) * y i) =
      ∑ m, ‖ft y m‖^2 * (χ m j * freq h a m).re := by
  have e := Grid.parse (Grid.lag (L (plant h hh p) a *ᵥ y) j.val) y
  simp only [ft_lag,ft_res,Grid.lag,Fin.cast_val_eq_self,Real.inner_apply] at e
  rw [← e]
  apply sum_congr rfl
  intro m _
  rw [← mul_assoc,← show χ m j = phase (Grid.grid m)^j.val from rfl]
  simpa [Complex.inner] using inner_factor (χ m j * freq h a m) 1 (ft y m)

def powers (Y : Sq p) (m : Fin p) := (∑ r, ‖ft (Y.col r) m‖^2) / (p:ℝ)

theorem powers_sum {Y : Sq p} (ht : (Y*Yᵀ).trace = 1) : ∑ m, powers Y m = 1 := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [powers,← Finset.sum_div]
  rw [sum_comm]
  simp_rw [Grid.power]
  rw [← Finset.mul_sum]
  have e : ∑ r, DiscreteIQC.IO.sq (Y.col r) = (Y*Yᵀ).trace := by
    simp only [DiscreteIQC.IO.sq,Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,Matrix.col,pow_two]
    rw [sum_comm]
  rw [e,ht,mul_one,div_self hp]

theorem corr_lag (hh : Summable fun j => ‖h j‖) (Y : Sq p) (j : Fin p) :
    corr h a (powers Y) j = lagSum (L (plant h hh p) a * (Y*Yᵀ)) j := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [corr,powers,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  rw [sum_comm]
  simp_rw [← spectral_sum hh]
  rw [← Finset.mul_sum,mul_div_cancel_left₀ _ hp,lagSum,← Matrix.mul_assoc,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  rfl

theorem toOZF (hh : Summable fun j => ‖h j‖) {W : Sq p}
    (hw : Feasible (L (plant h hh p) a) W) : OZFdual h a p := by
  obtain ⟨Y,rfl⟩ := factor hw.1 (d:=p) (by simpa using rank_le_card_width W)
  apply corr_form.mpr
  refine ⟨powers Y,fun m => div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (by positivity),
    powers_sum hw.2.1,?_,?_⟩
  · rw [corr_lag hh,lagSum]
    simp only [sub_zero]
    exact sum_nonneg fun i _ => diagonal_nonneg hw i
  intro j
  rw [corr_lag hh,corr_lag hh]
  exact lag_bound hw j
end Dim
