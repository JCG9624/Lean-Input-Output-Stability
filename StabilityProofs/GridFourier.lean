import InputOutput.DiscreteTime.COPEquivalence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
noncomputable section
namespace DiscreteIQC.IO.Grid
open OZF Finset Periodic Recovery
open scoped Fin.NatCast ComplexConjugate Real InnerProductSpace
set_option maxHeartbeats 1200000
variable {p N : ℕ} [NeZero p] {h : Sig}

/-- Negative representatives enumerate the same p-th roots in reverse order. -/
def grid (m : Fin p) : Ω := ((-(m.val:ℝ) / p * (2*π) : ℝ) : Ω)

omit [NeZero p] in
theorem root (m : Fin p) : phase (grid m) =
    Complex.exp (((m.val:ℂ) / p) * (2*π*Complex.I)) := by
  rw [grid,phase_exp]
  push_cast
  congr 1
  ring

theorem unity (m : Fin p) : phase (grid m) ^ p = 1 := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [root,← Complex.exp_nat_mul,Complex.exp_eq_one_iff]
  refine ⟨(m.val:ℤ),?_⟩
  push_cast
  field_simp

theorem distinct (m : Fin p) (hm : m ≠ 0) : phase (grid m) ≠ 1 := by
  rw [root,Ne,Complex.exp_eq_one_iff]
  rintro ⟨n,e⟩
  have ht : (2*(π:ℂ)*Complex.I) ≠ 0 := by
    have : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) this) Complex.I_ne_zero
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have eq : (m.val:ℤ) = n*p := by exact_mod_cast (div_eq_iff hp).mp (mul_right_cancel₀ ht e)
  have ha : 0 < (m.val:ℤ) := by exact_mod_cast (Fin.pos_iff_ne_zero.mpr hm)
  have hb : (m.val:ℤ) < p := by exact_mod_cast m.isLt
  by_cases hn : n ≤ 0
  · exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (Int.natCast_nonneg p))) (eq ▸ ha)
  have l := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ n by omega) (Int.natCast_nonneg p)
  omega

def χ (m i : Fin p) := phase (grid m) ^ i.val

theorem castχ (m : Fin p) (k : ℕ) : χ m (k:Fin p) = phase (grid m)^k := by
  rw [χ,Fin.val_natCast,← pow_eq_pow_mod k (unity m)]

theorem addχ (m a b : Fin p) : χ m (a+b) = χ m a * χ m b := by
  simp only [χ,Fin.val_add,← pow_eq_pow_mod (a.val+b.val) (unity m),pow_add]

theorem subχ (m i j : Fin p) : χ m (i-j) = χ m i * conj (χ m j) := by
  have e : χ m j * conj (χ m j) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [χ,norm_pow,phase_norm]
  calc
    _ = χ m (i-j) * (χ m j * conj (χ m j)) := by rw [e,mul_one]
    _ = _ := by rw [← mul_assoc,← addχ,sub_add_cancel]

omit [NeZero p] in
theorem swapχ (i j : Fin p) : χ i j = χ j i := by
  simp only [χ,root,← Complex.exp_nat_mul]
  congr 1
  ring

theorem orth (i j : Fin p) :
    ∑ m : Fin p, χ m i * conj (χ m j) = if i=j then (p:ℂ) else 0 := by
  simp_rw [← subχ,swapχ _ (i-j)]
  split
  · next e => simp [e,χ,root]
  · next e =>
    have hn := distinct (i-j) (sub_ne_zero.mpr e)
    unfold χ
    rw [Fin.sum_univ_eq_sum_range (fun n => phase (grid (i-j))^n)]
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    rw [geom_sum_mul,unity,sub_self,zero_mul]

def ft (y : Vec p) (m : Fin p) := ∑ i, χ m i * (y i : ℂ)

theorem cross (y x : Vec p) :
    ∑ m, ft y m * conj (ft x m) = (p:ℂ) * ∑ i, (y i:ℂ) * (x i:ℂ) := by
  simp only [ft,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have e (j : Fin p) : ∑ m, χ m j * (y j:ℂ) * (conj (χ m i) * (x i:ℂ)) =
      (if j=i then (p:ℂ) else 0) * ((y j:ℂ)*(x i:ℂ)) := by
    rw [← orth,sum_mul]
    apply sum_congr rfl
    intros;ring
  simp_rw [e]
  simp [ite_mul]

theorem parse (y x : Vec p) :
    ∑ m, ⟪ft y m,ft x m⟫_ℝ = (p:ℝ) * ∑ i, ⟪y i,x i⟫_ℝ := by
  have e := congrArg Complex.re (cross x y)
  simp [Complex.re_sum,Complex.mul_re] at e
  simpa [Complex.inner] using e
end DiscreteIQC.IO.Grid
