import Spectral
noncomputable section
namespace Dim
open Matrix Finset DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Grid
open scoped Fin.NatCast ComplexConjugate
variable {p : ℕ} [NeZero p] {h : ℕ → ℝ} {a : ℝ}

/-- The real part of the complex Fourier projector combines conjugate bins. -/
def atom (m : Fin p) : Sq p :=
  vecMulVec (Complex.re ∘ tone m) (Complex.re ∘ tone m) +
  vecMulVec (Complex.im ∘ tone m) (Complex.im ∘ tone m)

omit [NeZero p] in
theorem atom_pos (m : Fin p) : (atom m).PosSemidef := by
  have e (x : V p) : (vecMulVec x x).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star x
  exact (e _).add (e _)

omit [NeZero p] in
theorem atom_diag (m i : Fin p) : atom m i i = 1 := by
  have e : ‖tone m i‖ = 1 := by simp [tone,norm_pow,phase_norm]
  simp only [atom,Matrix.add_apply,vecMulVec_apply,Function.comp_apply,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,e,one_pow]

theorem atom_lag (hh : Summable fun j => ‖h j‖) (m i j : Fin p) :
    (L (plant h hh p) a * atom m) (i-j) i = (χ m j * freq h a m).re := by
  let A := L (plant h hh p) a
  let t := tone m
  have e : ((A *ᵥ (Complex.re ∘ t)) (i-j) : ℂ) +
      ((A *ᵥ (Complex.im ∘ t)) (i-j) : ℂ)*Complex.I = freq h a m * t (i-j) := by
    have b := Grid.eig hh m (i-j)
    unfold Periodic.liftC at b
    simp only [A,action,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,
      Complex.ofReal_mul,Function.comp_apply,freq,sub_mul]
    rw [← b]
    conv_rhs => rhs; rw [← Complex.re_add_im (t (i-j))]
    dsimp [t];ring
  have shift : t (i-j) = t i * χ m j := by
    simpa only [t,χ,Fin.cast_val_eq_self] using tone_shift m i j.val
  have unit : t i * conj (t i) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [t,tone,norm_pow,phase_norm]
  have u := congrArg (fun z => (z * conj (t i)).re) e
  have b : freq h a m * t (i-j) * conj (t i) = χ m j * freq h a m := by
    rw [shift];linear_combination χ m j * freq h a m * unit
  rw [b] at u
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_im,Complex.I_re,Complex.conj_im,Complex.conj_re] at u
  rw [atom,Matrix.mul_add,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec]
  change (A *ᵥ (Complex.re ∘ t)) (i-j) * (t i).re +
    (A *ᵥ (Complex.im ∘ t)) (i-j) * (t i).im = _
  rw [Complex.mul_re]
  linear_combination u

def synthesis (w : V p) := ∑ m, (w m/(p:ℝ)) • atom m

omit [NeZero p] in
theorem synth_pos {w : V p} (hw : ∀ m, 0 ≤ w m) : (synthesis w).PosSemidef := by
  unfold synthesis
  induction (univ : Finset (Fin p)) using Finset.induction_on with
  | empty => rw [sum_empty]; exact Matrix.PosSemidef.zero
  | @insert m t e ih =>
    rw [sum_insert e]
    exact ((atom_pos m).smul (div_nonneg (hw m) (Nat.cast_nonneg p))).add ih
theorem synth_trace {w : V p} (hw : ∑ m, w m = 1) : (synthesis w).trace = 1 := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [synthesis,Matrix.trace,diag_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    atom_diag,mul_one,← Finset.sum_div,hw,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem synth_entry (hh : Summable fun j => ‖h j‖) (w : V p) (i j : Fin p) :
    (L (plant h hh p) a * synthesis w) (i-j) i = corr h a w j / p := by
  simp only [synthesis,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,atom_lag hh,div_mul_eq_mul_div,corr,Finset.sum_div]

theorem fromOZF (hh : Summable fun j => ‖h j‖) (z : OZFdual h a p) :
    ∃ W, Feasible (L (plant h hh p) a) W := by
  obtain ⟨w,hw,unit,nn,peak⟩ := corr_form.mp z
  let R := L (plant h hh p) a * synthesis w
  have e (i j : Fin p) : R j i = corr h a w (i-j) / p := by
    simpa [R] using synth_entry (a:=a) hh w i (i-j)
  have b (i j : Fin (p+1)) : border R j i ≤ border R i i := by
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [border,Fin.cases_zero,
      Fin.cases_succ,e,sub_self]
    · exact le_rfl
    · exact le_rfl
    · exact div_nonneg nn (Nat.cast_nonneg _)
    · exact div_le_div_of_nonneg_right (peak _) (Nat.cast_nonneg _)
  exact ⟨synthesis w,synth_pos hw,synth_trace unit,fun σ =>
    sum_nonneg fun i _ => sub_nonneg.mpr (b i (σ i))⟩

theorem unrestricted (hh : Summable fun j => ‖h j‖) :
    (∃ W, Feasible (L (plant h hh p) a) W) ↔ OZFdual h a p :=
  ⟨fun ⟨_,u⟩ => toOZF hh u,fromOZF hh⟩
end Dim
