import LiftBase
noncomputable section
namespace LiftCOP
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.OZF Finset MeasureTheory
variable {d n : ℕ} {h : ℕ → ℝ}

theorem freqNeg {M : Block n} (hh : Summable fun i => ‖h i‖) (t : Strict h M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : S,
    Q (blockForm (delays n) M) ((conv_gain h hh).restrict₂ w) w ≤ -ε * ‖w‖^2 := by
  obtain ⟨ε, he, ht⟩ := t
  have hf : StrictFDI (delays n) M (H h) ε := Filter.Eventually.of_forall ht
  let d := delays n
  have hg := conv_gain h hh
  have rep := conv_rep h hh
  refine ⟨ε,he,fun w => ?_⟩
  rw [parseval_block,← DiscreteIQC.parseval Complex.ofRealLI w,← integral_const_mul]
  have hi : Integrable (fun ω => ‖FT w ω‖^2) μ :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp (FT w)) (by decide)
  apply integral_mono_ae (integrable _ _ _) (hi.const_mul _)
  filter_upwards [spectrum_ae d (hg.restrict₂ w) w,rep w,hf] with ω hs hr hf'
  change FT (hg.restrict₂ w) ω = H h ω (FT w ω) at hr
  rw [hs,hr]
  exact hf' _

theorem oneChannel (B : Form S S) {g ε : ℝ} (hg : 1 ≤ g) (he : 0 < ε)
    (v u w : S) (hu : ‖u‖ ≤ g * ‖w‖) (hn : Q B u w ≤ -ε * ‖w‖^2) :
    Q B v w + ε/2 * ‖w‖^2 ≤ (‖B‖ + (2*‖B‖*g)^2/(2*ε)) * ‖v-u‖^2 := by
  have wg := le_mul_of_one_le_left (norm_nonneg w) hg
  have hy : ‖(u,w)‖ ≤ g * ‖w‖ := by rw [Prod.norm_mk]; exact max_le hu wg
  have hz : ‖(v,w)‖ ≤ ‖v-u‖ + g * ‖w‖ := by
    rw [Prod.norm_mk]
    have tr : ‖v‖ ≤ ‖v-u‖ + ‖u‖ := by simpa using norm_add_le (v-u) u
    apply max_le <;> linarith [norm_nonneg (v-u)]
  have bound (a b : Pair) : B a b ≤ ‖B‖ * ‖a‖ * ‖b‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using B.le_opNorm₂ a b)
  have hr : ‖(v-u,(0:S))‖ = ‖v-u‖ := by simp [Prod.norm_mk]
  have h1 := (bound (v-u,0) (v,w)).trans
    (mul_le_mul_of_nonneg_left hz (mul_nonneg B.opNorm_nonneg (norm_nonneg _)))
  have h2 := (bound (u,w) (v-u,0)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy B.opNorm_nonneg) (norm_nonneg _))
  rw [hr] at h1 h2
  have young : 2*‖B‖*g*‖w‖*‖v-u‖ ≤ ε/2*‖w‖^2 + (2*‖B‖*g)^2/(2*ε)*‖v-u‖^2 := by
    rw [← sub_le_iff_le_add',div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (ε*‖w‖-2*‖B‖*g*‖v-u‖)]
  linarith only [Q_sub B v u w,h1,h2,hn,young]

def chan (v : Seq₂ (E d)) (i : Fin d) : S :=
  ⟨ch v i,(finite_iff_mem _).mp (by
    obtain ⟨b,hb⟩ := (finite_iff_mem _).mpr (lp.memℓp v)
    refine ⟨b,fun N => le_trans ?_ (hb N)⟩
    rw [splitEn]
    exact single_le_sum (f:=fun j => en (energy ℝ) (ch v j) N) (fun j _ => en_nonneg _ _) (mem_univ i))⟩

theorem chanNorm (v : Seq₂ (E d)) : ∑ i, ‖chan v i‖^2 = ‖v‖^2 := by
  have ns {X : Type} [NormedAddCommGroup X] (w : Seq₂ X) :
      HasSum (fun t => ‖w t‖^2) (‖w‖^2) := by
    have b := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) w
    simp at b
    rw [b]
    exact ((finiteEnergy_iff _).mp ((finite_iff_mem _).mpr (lp.memℓp w))).hasSum
  have h1 := hasSum_sum (s:=univ) (fun i _ => ns (chan v i))
  apply h1.unique
  have e := ns v
  simp only [EuclideanSpace.norm_sq_eq] at e
  exact e

theorem graphSum {M : Block n} (hm : ValidD M d) {f : MapD d} (hf : Dim.Allowed 1 f)
    (v w : Seq₂ (E d)) (hw : ∀ j, (w j).ofLp = f (v j).ofLp) :
    0 ≤ ∑ i, Q (blockForm (delays n) M) (chan v i) (chan w i) := by
  refine HasSum.nonneg ?_ (hasSum_sum (s:=univ) (fun i _ =>
    window_sum (delays n) M (chan v i) (chan w i)))
  intro k
  let s := fun i : Fin n => if delays n i ≤ k then (v (k-delays n i)).ofLp else 0
  have a (j : Fin d) : window (delays n) (chan v j,chan w j) k =
      Sum.elim (fun i => f (s i) j) (fun i => s i j - f (s i) j) := by
    funext i
    cases i with
    | inl i =>
      change shift ℝ (delays n i) (fun t => (w t).ofLp j) k = f (s i) j
      rw [shift_apply]
      simp only [s,hw]
      split <;> simp [hf.1]
    | inr i =>
      change shift ℝ (delays n i) (fun t => (v t).ofLp j - (w t).ofLp j) k =
        s i j - f (s i) j
      rw [shift_apply]
      simp only [s,hw]
      split <;> simp [hf.1]
  simp only [a]
  exact hm f hf s

theorem sufficient {D : Set ℕ} (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖)
    (test : TestD h D) : Stable h D := by
  obtain ⟨n,_,M,_,valid,st⟩ := test
  obtain ⟨ε,he,neg⟩ := freqNeg hh st
  let B := blockForm (delays n) M
  let g := max 1 (Real.sqrt ((∑' i, ‖h i‖)^2))
  have g1 : 1 ≤ g := le_max_left _ _
  let c := ‖B‖ + (2*‖B‖*g)^2/(2*ε)
  have hc : 0 ≤ c := by unfold c; positivity
  let K := (1 + g * Real.sqrt (c / (ε/2)))^2
  have hk : 0 ≤ K := sq_nonneg _
  refine ⟨K+1,by linarith,?_⟩
  intro d hd f hf s N
  have est (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      Estimate (energy (E d)) (DiscreteIQC.residual (loop h f) t) (K * ·) := by
    intro x hx b hb
    let v : Seq₂ (E d) := ⟨x,(finite_iff_mem _).mp hx⟩
    let w := (memGain (scaleAllowed hf ht ht')).restrict₂ v
    let u := (plantGain hh).restrict₂ w
    have pos := graphSum (valid d hd) (scaleAllowed hf ht ht') v w (fun _ => rfl)
    have su := sum_le_sum (s:=univ) (fun i _ => oneChannel B g1 he
      (chan v i) (chan u i) (chan w i) ((conv_gain h hh).norm_bound (chan w i)) (neg (chan w i)))
    have dif (i : Fin d) : chan v i - chan u i = chan (v-u) i := by rfl
    simp only [dif,sum_add_distrib,← mul_sum,chanNorm] at su
    have e : ε/2 * ‖w‖^2 ≤ c * ‖v-u‖^2 := (le_add_of_nonneg_left pos).trans su
    have wle : ‖w‖ ≤ Real.sqrt (c / (ε/2)) * ‖v-u‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith
    have tri : ‖v‖ ≤ ‖v-u‖ + ‖u‖ := by simpa using norm_add_le (v-u) u
    have eu : ‖u‖ ≤ g * ‖w‖ := (plantGain hh).norm_bound w
    have vbd : ‖v‖ ≤ (1 + g * Real.sqrt (c / (ε/2))) * ‖v-u‖ := by
      linarith [mul_le_mul_of_nonneg_left wle (by linarith : 0 ≤ g)]
    have diff : (⇑(v-u) : Signal (E d)) = DiscreteIQC.residual (loop h f) t x := by
      funext j
      ext i
      change (x j).ofLp i - conv h (t • ch (mem f x) i) j =
        (x j).ofLp i - t * conv h (ch (mem f x) i) j
      rw [map_smul];rfl
    have hr : ‖v-u‖^2 ≤ b := (bounded_iff_norm _ _).mp (by rw [diff]; exact hb)
    apply (bounded_iff_norm v _).mpr
    have hs := pow_le_pow_left₀ (norm_nonneg _) vbd 2
    rw [mul_pow] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hr hk)
  have sol := endpoint (loop h f) ((plantGain hh).comp (memGain hf)) hk
    (fun t _ _ => wp h f h0 t) est
  have z := sol.2 (DiscreteIQC.residual (loop h f) 1 s) N
  rw [(wp h f h0 1).left] at z
  have t := (memGain hf).2 s N
  rw [one_mul] at t
  have e : DiscreteIQC.residual (loop h f) 1 s = s - plant h (mem f s) := by
    funext j; simp [DiscreteIQC.residual,loop]
  rw [e] at z
  exact t.trans (z.trans (mul_le_mul_of_nonneg_right (by linarith) (en_nonneg _ _)))

theorem uniform_iff (D : Set ℕ) (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖) :
    Stable h D ↔ TestD h D := ⟨necessary hh,sufficient h0 hh⟩
end LiftCOP
