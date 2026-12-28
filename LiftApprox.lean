import LiftLag
/-! The error is exactly a positive constant, independent of frequency. -/
noncomputable section
namespace LiftCOP.FIR
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.OZF Finset
variable {n L : ℕ} {m : Ω → ℂ}

theorem one_lag (j : ℤ) (hL : 0 < L) (hn : L*j.natAbs < n) :
    Anchored n (fun ω => lag j ω + ((L:ℂ)⁻¹)) := by
  by_cases hj : j = 0
  · subst j
    simpa [lag,tone] using (constant (n:=n) (by omega)
      (c:=(L:ℝ)⁻¹) (by positivity))
  obtain ⟨σ,e⟩ := cycle_symbol j hj L hn
  have a := scale (single_atom σ) (c:=(L:ℝ)⁻¹) (by positivity)
  convert a using 1
  funext ω
  rw [e,Complex.ofReal_inv,Complex.ofReal_natCast]
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [mul_add,mul_one,inv_mul_cancel_left₀ hl,add_comm]

/-- All lags use the very same window. -/
theorem simultaneous {I : Type} [Fintype I] {c : ℝ} (hc : 0 ≤ c)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (j : I → ℤ) (hL : 0 < L)
    (hn : 0 < n) (size : ∀ i, L*(j i).natAbs < n) :
    Anchored n (fun ω => ((c:ℂ) + ∑ i, (a i:ℂ)*lag (j i) ω) +
      (((∑ i, a i) / (L:ℝ) : ℝ) : ℂ)) := by
  have p := plus (constant hn hc) (add_all
    (fun i ω => (a i:ℂ) * (lag (j i) ω + (L:ℂ)⁻¹))
    (fun i => scale (one_lag (j i) hL (size i)) (ha i)))
  convert p using 1
  funext ω
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sum,Complex.ofReal_natCast,
    mul_add,sum_add_distrib,← sum_mul,div_eq_mul_inv,add_assoc]

/-- Any strictly positive constant perturbation has an exact anchored realisation. -/
theorem shift (hm : Usual m) {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ Anchored n (fun ω => m ω + (δ:ℂ)) := by
  obtain ⟨I,inst,c,a,j,hc,ha,e⟩ := hm
  let A := ∑ i, a i
  have pos : 0 ≤ A := sum_nonneg (fun i _ => ha i)
  obtain ⟨L,hL⟩ := exists_nat_gt (A/δ)
  have lp : 0 < (L:ℝ) := lt_of_le_of_lt (by positivity) hL
  have small : A/(L:ℝ) < δ := (div_lt_iff₀ lp).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hd).mp hL)
  let n := (univ.sup fun i => L*(j i).natAbs) + 1
  have hn : 0 < n := Nat.succ_pos _
  have size (i : I) : L*(j i).natAbs < n :=
    Nat.lt_succ_of_le (le_sup (f:=fun i => L*(j i).natAbs) (mem_univ i))
  have p := plus (simultaneous hc ha j (L:=L) (by exact_mod_cast lp) hn size)
    (constant hn (sub_nonneg.mpr small.le))
  refine ⟨n,hn,?_⟩
  convert p using 1
  funext ω
  rw [e,Complex.ofReal_sub]
  unfold A
  ring

theorem uniform_approx (hm : Usual m) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Perm n → ℝ, (∀ σ, 0 ≤ a σ) ∧
      ∀ ω, ‖symbol (delays n) (mix a) ω - m ω‖ < ε := by
  obtain ⟨n,hn,a,ha,e⟩ := shift hm (half_pos he)
  refine ⟨n,hn,a,ha,fun ω => ?_⟩
  rw [e,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos he)]
  exact half_lt_self he
end LiftCOP.FIR
