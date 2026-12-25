import StabilityProofs.Peak.Local
import StabilityProofs.Peak.Necessary
noncomputable section
namespace Peak
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset Filter
open scoped Topology
set_option maxHeartbeats 1500000
variable {h s y : Sig}

theorem localBound (hh : Summable fun k => ‖h k‖) {φ : ℝ → ℝ} (hf : Slope φ)
    (s : Sig) (t N M L : ℕ) (hn : N ≤ M) (hl : N+M ≤ L)
    {a : ℝ} (ha : 0 < a) (no : ¬ ∃ p, Approx h N a p) :
    a^2*(1+a)*(peak s L t)^2 ≤ a^2*(lag (peak s L) t L)^2 +
    2*(1+a)*((peak (s-conv h (φ ∘ s)) (2*L) t)^2 + (far h s M L t)^2) := by
  let b := peak s L t
  let d := peak (s-conv h (φ ∘ s)) (2*L) t
  let r := far h s M L t
  have hb : 0 ≤ b := pn _ _ _
  have w : 0 ≤ 2*(1+a)*(d^2+r^2) := by positivity
  rcases hb.eq_or_lt with u|u
  · change _ * b^2 ≤ _ + 2*(1+a)*(d^2+r^2)
    rw [← u]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    exact add_nonneg (by positivity) w
  by_cases l : peak s (2*L) t ≤ (1+a)*b
  · have v : a*b < d+r := lt_of_not_ge fun k => no (makeApprox hh hf s t N M L hn hl a u l k)
    have j : (a*b)^2 ≤ 2*(d^2+r^2) := by nlinarith [mul_nonneg ha.le hb,sq_nonneg (d-r)]
    apply le_add_of_nonneg_of_le (by positivity)
    change _ * b^2 ≤ 2*(1+a)*(d^2+r^2)
    linarith only [mul_le_mul_of_nonneg_left j (show 0 ≤ 1+a by positivity)]
  have m := (lt_of_not_ge l).trans_le (double s L t)
  have v : (1+a)*b < lag (peak s L) t L :=
    (lt_max_iff.mp m).resolve_left (by nlinarith)
  have j : (1+a)*b^2 ≤ lag (peak s L) t L ^ 2 := by
    have k : 0 ≤ (1+a)*b := by positivity
    nlinarith [mul_nonneg (show 0 ≤ a+a^2 by positivity) (sq_nonneg b)]
  apply le_add_of_le_of_nonneg _ w
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left j (sq_nonneg _)

theorem sufficient (hh : Summable fun k => ‖h k‖) (no : ¬ Past h) : Gain h := by
  have bad : ¬ ∀ n, ∃ p, Approx h n (eps n) p := fun l => no (compactPast l)
  obtain ⟨N,hN⟩ := not_forall.mp bad
  let a := eps N
  have ha : 0 < a := eps_pos _
  have l : Tendsto (fun m => 4*(1+a)*mass h m ^ 2) atTop (𝓝 0) := by
    simpa using ((mass_lim h).pow 2).const_mul (4*(1+a))
  obtain ⟨M,hm,he⟩ := ((eventually_ge_atTop N).and
    (l.eventually (gt_mem_nhds (show (0:ℝ) < a^3 by positivity)))).exists
  let L := N+M
  let c := a^3 - 4*(1+a)*mass h M ^ 2
  have hc : 0 < c := sub_pos.mpr he
  refine ⟨2*(1+a)*(((2*L:ℕ):ℝ)+1)/c,by positivity,fun φ hf s n => ?_⟩
  let d := s-conv h (φ ∘ s)
  let B := peak s L
  have h1 : a^2*(1+a)*E B n ≤ a^2*E (fun t => lag B t L) n +
      2*(1+a)*(E (peak d (2*L)) n + E (far h s M L) n) := by
    simp only [esq,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun t _ => localBound hh hf s t N M L hm le_rfl ha hN
  have h2 := mul_le_mul_of_nonneg_left (lagE B L n) (sq_nonneg a)
  have h3 := mul_le_mul_of_nonneg_left
    (add_le_add (energy_peak d (2*L) n) (farE hh s M L n)) (show 0 ≤ 2*(1+a) by positivity)
  have h4 : E s n ≤ E B n := by
    rw [esq,esq]
    exact sum_le_sum fun t _ => sq_le_sq.mpr ((pk0 s L t).trans (le_abs_self _))
  apply h4.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  change E B n * c ≤ _ * E d n
  unfold c; unfold B at h1 h2 ⊢
  linarith only [h1,h2,h3]

theorem gain_past (hh : Summable fun k => ‖h k‖) : Gain h ↔ ¬ Past h := by
  refine ⟨?_,sufficient hh⟩
  rintro ⟨g,hg,ga⟩
  exact noPast hh fun φ hf => ⟨g,hg,ga φ hf⟩

theorem individual_iff (hh : Summable fun k => ‖h k‖) : Individual h ↔ Robust h := by
  rw [← gain_iff hh]
  refine ⟨fun hi => sufficient hh (noPast hh hi),?_⟩
  rintro ⟨g,hg,ga⟩ φ hf
  exact ⟨g,hg,ga φ hf⟩
end Peak
