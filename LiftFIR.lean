import LiftApprox
/-! Strict frequency tests in anchored, lag and normalised coordinates. -/
noncomputable section
namespace LiftCOP.FIR
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.OZF DiscreteIQC.IO.Recovery Finset
open scoped ComplexConjugate
variable {h : ℕ → ℝ} {m : Ω → ℂ} {k : ℝ}

def Margin (h : ℕ → ℝ) (m : Ω → ℂ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ ω, ε ≤ (conj (1 - H h ω 1) * m ω).re

def Test (h : ℕ → ℝ) := ∃ m, Usual m ∧ Margin h m

def Normalized (h : ℕ → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℝ) (j : I → ℤ),
    (∀ i, j i ≠ 0) ∧ (∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ 1 ∧
    Margin h (fun ω => 1 - ∑ i, (a i : ℂ) * tone (j i) ω)

theorem robust (hh : Summable fun i => ‖h i‖) (hm : Margin h m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Ω → ℂ, (∀ ω, ‖u ω - m ω‖ ≤ δ) → Margin h u := by
  obtain ⟨ε,he,hf⟩ := hm
  have ct : Continuous (fun ω => ‖1 - H h ω 1‖) := by
    simp only [H,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,mul_one]
    exact (continuous_const.sub (response_cont hh)).norm
  obtain ⟨ω₀,_,maxi⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty ct.continuousOn
  let B := ‖1 - H h ω₀ 1‖ + 1
  have hb : 0 < B := by unfold B; positivity
  refine ⟨ε/2/B,by positivity,fun u hu => ⟨ε/2,half_pos he,fun ω => ?_⟩⟩
  have bound : ‖1 - H h ω 1‖ ≤ B :=
    le_trans (maxi (Set.mem_univ ω)) (le_add_of_nonneg_right zero_le_one)
  have a := (le_abs_self _).trans
    (Complex.abs_re_le_norm (conj (1-H h ω 1) * (m ω-u ω)))
  rw [norm_mul,Complex.norm_conj,norm_sub_rev (m ω)] at a
  have b := a.trans (mul_le_mul bound (hu ω) (norm_nonneg _) hb.le)
  rw [mul_div_cancel₀ _ hb.ne',mul_sub,Complex.sub_re] at b
  linarith [hf ω]

theorem anchored_iff (hh : Summable fun i => ‖h i‖) : OZFtest h ↔ Test h := by
  constructor
  · rintro ⟨n,_,a,_,hd,hf⟩
    exact ⟨_,ofDHD hd,hf⟩
  rintro ⟨m,hm,hf⟩
  obtain ⟨δ,hd,b⟩ := robust hh hf
  obtain ⟨n,hn,a,ha,e⟩ := uniform_approx hm hd
  exact ⟨n,hn,a,ha,mixDHD ha,b _ (fun ω => (e ω).le)⟩

theorem normalized_test (hN : Normalized h) : Test h := by
  obtain ⟨I,inst,a,j,_,ha,hs,b⟩ := hN
  refine ⟨_,⟨I,inst,1-∑ i, a i,a,j,sub_nonneg.mpr hs,ha,?_⟩,b⟩
  intro ω
  simp only [lag,mul_sub,mul_one,sum_sub_distrib,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_sum]
  ring

theorem rescale_margin (hm : Margin h m) {c : ℝ} (hc : 0 < c) :
    Margin h (fun ω => m ω / (c:ℂ)) := by
  obtain ⟨ε,he,b⟩ := hm
  refine ⟨ε/c,by positivity,fun ω => ?_⟩
  dsimp only
  rw [← mul_div_assoc,Complex.div_ofReal_re]
  exact div_le_div_of_nonneg_right (b ω) hc.le

theorem normalized_iff (hh : Summable fun i => ‖h i‖) : Normalized h ↔ Test h := by
  refine ⟨normalized_test,?_⟩
  rintro ⟨m,⟨I,inst,c,a,j,hc,ha,e⟩,hf⟩
  obtain ⟨δ,hd,b⟩ := robust hh hf
  let r := fun i => if j i = 0 then (1:ℤ) else j i
  let w := fun i => if j i = 0 then (0:ℝ) else a i
  have nz (i) : r i ≠ 0 := by unfold r; split; exact one_ne_zero; assumption
  have hw (i) : 0 ≤ w i := by unfold w; split; exact le_rfl; exact ha i
  have clean (ω) : m ω = (c:ℂ) + ∑ i, (w i:ℂ) * lag (r i) ω := by
    rw [e]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases u : j i = 0 <;> simp [w,r,u,lag,tone]
  let A := ∑ i, w i
  have hA : 0 ≤ A := sum_nonneg fun i _ => hw i
  let C := c + A + δ
  have hC : 0 < C := by unfold C; positivity
  have mb := b (fun ω => m ω + (δ:ℂ)) (fun ω => by
    simp [Complex.norm_real,abs_of_pos hd])
  refine ⟨I,inst,fun i => w i/C,r,nz,fun i => div_nonneg (hw i) hC.le,?_,?_⟩
  · rw [← sum_div,div_le_iff₀ hC,one_mul]
    change A ≤ c + A + δ
    linarith
  convert rescale_margin mb hC using 1
  funext ω
  rw [clean]
  simp only [Complex.ofReal_div,div_mul_eq_mul_div,← sum_div,lag,mul_sub,mul_one,
    sum_sub_distrib]
  have nz : (C:ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  field_simp
  simp only [C,A,Complex.ofReal_add,Complex.ofReal_sum]
  ring

end LiftCOP.FIR
