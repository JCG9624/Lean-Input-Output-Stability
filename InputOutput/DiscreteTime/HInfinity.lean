module
public import InputOutput.DiscreteTime.LTI
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Ring

/-! # The boundary H∞ norm equals the real induced ℓ² norm
Use two real experiments to test a complex direction. The demodulated
response gives partial Fourier sums. Their Cesàro means converge in L².
-/
@[expose] public noncomputable section
namespace DiscreteIQC
open MeasureTheory Filter Topology
variable {l m : ℕ} {a : ℝ} {G : Signal (RVec m) →ₗ[ℝ] Signal (RVec l)}

namespace Tone

def pair (x y : RVec m) : CVec m := embed m x + Complex.I • embed m y

theorem pair_sq (x y : RVec m) : ‖pair x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(x i : ℂ) + Complex.I * (y i : ℂ)‖^2 = _
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]

theorem pair_rot (c : ℂ) (x y : RVec m) :
    pair (c.re • x - c.im • y) (c.im • x + c.re • y) = c • pair x y := by
  apply PiLp.ext
  intro i
  apply Complex.ext <;> simp [pair,embed]; ring

def tone (c : ℂ) (u v : RVec m) : ℕ → RVec m × RVec m
  | 0 => (u,v)
  | n+1 => let z := tone c u v n
           (c.re • z.1 - c.im • z.2, c.im • z.1 + c.re • z.2)

def x (c : ℂ) (u v : RVec m) : Signal (RVec m) := fun n => (tone c u v n).1
def y (c : ℂ) (u v : RVec m) : Signal (RVec m) := fun n => (tone c u v n).2

theorem tone_norm (c : ℂ) (hc : ‖c‖ = 1) (u v : RVec m) (n : ℕ) :
    ‖pair (x c u v n) (y c u v n)‖ = ‖pair u v‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold x y at *
    rw [tone,pair_rot,norm_smul,hc,one_mul,ih]

theorem x_step (c : ℂ) (u v : RVec m) :
    x c u v = (impulse 0 u : Signal (RVec m)) +
      delay _ (c.re • x c u v - c.im • y c u v) := by
  funext n
  cases n <;> simp [impulse,x,y,tone]

theorem y_step (c : ℂ) (u v : RVec m) :
    y c u v = (impulse 0 v : Signal (RVec m)) +
      delay _ (c.im • x c u v + c.re • y c u v) := by
  funext n
  cases n <;> simp [impulse,x,y,tone]

def out (G : Signal (RVec m) →ₗ[ℝ] Signal (RVec l)) (c : ℂ) (u v : RVec m) (n : ℕ) :=
  pair (G (x c u v) n) (G (y c u v) n)

def coeff (G : Signal (RVec m) →ₗ[ℝ] Signal (RVec l)) (u v : RVec m) (n : ℕ) :=
  pair (G (impulse 0 u) n) (G (impulse 0 v) n)

theorem out_step (ti : TimeInvariant G) (c : ℂ) (u v : RVec m) (n : ℕ) :
    out G c u v n = coeff G u v n +
      (match n with | 0 => 0 | k+1 => c • out G c u v k) := by
  unfold out coeff
  conv => lhs; arg 1; rw [x_step c u v,map_add G,ti]
  conv => lhs; arg 2; rw [y_step c u v,map_add G,ti]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Pi.add_apply,delay_succ,map_sub,map_add,map_smul,Pi.sub_apply,Pi.smul_apply]
    rw [← pair_rot]
    simp only [pair,map_add,smul_add]
    abel

def partialSum (G : Signal (RVec m) →ₗ[ℝ] Signal (RVec l)) (u v : RVec m)
    (n : ℕ) (ω : Ω) := ∑ k ∈ Finset.range (n+1), phase ω ^ k • coeff G u v k

theorem demod (ti : TimeInvariant G) (u v : RVec m) (ω : Ω) (n : ℕ) :
    partialSum G u v n ω = phase ω ^ n • out G (phase ω)⁻¹ u v n := by
  have hn : phase ω ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm]; norm_num)
  induction n with
  | zero => simp [partialSum,out_step ti]
  | succ n ih =>
    unfold partialSum at *
    rw [Finset.sum_range_succ, ih, out_step ti _ _ _ (n+1)]
    simp only [smul_add,smul_smul,pow_succ,mul_inv_cancel_right₀ hn]
    exact add_comm _ _

theorem exact_gain (hg : GainSq G a) : GainSq G (‖onEnergy hg‖^2) := by
  apply gain_of_global_bound (linear_gain_causal hg) (sq_nonneg _)
  intro w
  refine ⟨onEnergy hg w, rfl, ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((onEnergy hg).le_opNorm w) 2

theorem energy_bound (hg : GainSq G a) (ti : TimeInvariant G)
    (u v : RVec m) (ω : Ω) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖partialSum G u v n ω‖^2 ≤
      N * (‖onEnergy hg‖ * ‖pair u v‖)^2 := by
  let c := (phase ω)⁻¹
  have hc : ‖c‖ = 1 := by simp [c,phase_norm]
  have h := add_le_add ((exact_gain hg).2 (x c u v) N) ((exact_gain hg).2 (y c u v) N)
  rw [← mul_add] at h
  simp only [en_eq_sum, ← Finset.sum_add_distrib, ← pair_sq,tone_norm c hc] at h
  simp only [demod ti, norm_smul,norm_pow,phase_norm,one_pow,one_mul]
  refine h.trans ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_pow]
  exact le_of_eq (by ring)

def avg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℕ → E) (N : ℕ) :=
  (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, f n

theorem avg_bound (hg : GainSq G a) (ti : TimeInvariant G)
    (u v : RVec m) (ω : Ω) (N : ℕ) :
    ‖avg (fun n => partialSum G u v n ω) N‖ ≤ ‖onEnergy hg‖ * ‖pair u v‖ := by
  by_cases hn : N = 0
  · subst N
    simp [avg,mul_nonneg]
  have hp : (0 : ℝ) < N := by positivity
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun _ => (1 : ℝ)) (fun n => ‖partialSum G u v n ω‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (energy_bound hg ti u v ω N) hp.le).trans ?_)
  exact le_of_eq (by ring)

theorem partial_ae (G : Signal (RVec m) →ₗ[ℝ] Signal (RVec l)) (u v : RVec m) (n : ℕ) :
    ∀ᵐ ω ∂μ, (∑ k ∈ Finset.range (n+1), wave k (coeff G u v k)) ω =
      partialSum G u v n ω := by
  filter_upwards [Lp.coeFn_finsetSum (Finset.range (n+1)) (fun k => wave k (coeff G u v k)),
    ae_all_iff.mpr (fun k => wave_ae k (coeff G u v k))] with ω hs hw
  rw [hs,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  clear hk
  rw [hw]
  have hp : fourier (-(k : ℤ)) ω = phase ω ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, neg_add, fourier_add, ih, pow_succ]; rfl
  rw [hp]

theorem avg_ae (f : ℕ → Spectrum (CVec l)) (N : ℕ) :
    ∀ᵐ ω ∂μ, avg f N ω = avg (fun n => f n ω) N := by
  filter_upwards [Lp.coeFn_smul (N : ℝ)⁻¹ (∑ n ∈ Finset.range N, f n),
    Lp.coeFn_finsetSum (Finset.range N) f] with ω ha hb
  rw [avg,ha,Pi.smul_apply,hb,Finset.sum_apply]
  rfl

def channel (hg : GainSq G a) (u : RVec m) :=
  dtft (embed l) (onEnergy hg (impulse 0 u))

theorem series (hg : GainSq G a) (u v : RVec m) :
    HasSum (fun k => wave k (coeff G u v k)) (channel hg u + Complex.I • channel hg v) := by
  have h := (dtft_series (embed l) (onEnergy hg (impulse 0 u))).add
    ((dtft_series (embed l) (onEnergy hg (impulse 0 v))).const_smul Complex.I)
  refine HasSum.congr_fun h ?_
  intro n
  let b := embed l (G (impulse 0 u) n)
  let d := embed l (G (impulse 0 v) n)
  symm
  change wave n b + Complex.I • wave n d = wave n (b + Complex.I • d)
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (wave n b) (Complex.I • wave n d),
    Lp.coeFn_smul Complex.I (wave n d), wave_ae n b, wave_ae n d,
    wave_ae n (b + Complex.I • d)] with ω h₁ h₂ hb hd he
  rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,hb,hd,he,smul_add,smul_comm Complex.I]

theorem direction (hg : GainSq G a) (ti : TimeInvariant G) (u v : RVec m) :
    ∀ᵐ ω ∂μ, ‖response hg ω (pair u v)‖ ≤ ‖onEnergy hg‖ * ‖pair u v‖ := by
  let f := fun n : ℕ => ∑ k ∈ Finset.range (n+1), wave k (coeff G u v k)
  have ht : Tendsto f atTop (𝓝 (channel hg u + Complex.I • channel hg v)) :=
    (series hg u v).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  obtain ⟨r, hr, h⟩ := (tendstoInMeasure_of_tendsto_Lp ht.cesaro_smul).exists_seq_tendsto_ae
  filter_upwards [h,ae_all_iff.mpr (avg_ae f),ae_all_iff.mpr (partial_ae G u v),
    Lp.coeFn_add (channel hg u) (Complex.I • channel hg v),
    Lp.coeFn_smul Complex.I (channel hg v),
    response_impulse hg u,response_impulse hg v] with ω ht' hav hs ha hb hu hv
  change channel hg u ω = _ at hu
  change channel hg v ω = _ at hv
  rw [ha,Pi.add_apply,hb,Pi.smul_apply,hu,hv,← map_smul,← map_add] at ht'
  apply le_of_tendsto ht'.norm
  refine Eventually.of_forall fun i => ?_
  change ‖avg f (r i) ω‖ ≤ _
  rw [hav, show (fun n => f n ω) = (fun n => partialSum G u v n ω) from funext hs]
  exact avg_bound hg ti u v ω _

theorem complex_direction (hg : GainSq G a) (ti : TimeInvariant G) (z : CVec m) :
    ∀ᵐ ω ∂μ, ‖response hg ω z‖ ≤ ‖onEnergy hg‖ * ‖z‖ := by
  let u : RVec m := WithLp.toLp 2 (fun i => (z i).re)
  let v : RVec m := WithLp.toLp 2 (fun i => (z i).im)
  have he : pair u v = z := by
    apply PiLp.ext
    intro i
    change ((z i).re : ℂ) + Complex.I * ((z i).im : ℂ) = z i
    rw [mul_comm,Complex.re_add_im]
  rw [← he]
  exact direction hg ti _ _

end Tone

theorem response_bound (hg : GainSq G a) (ti : TimeInvariant G) :
    ∀ᵐ ω ∂μ, ‖response hg ω‖ ≤ ‖onEnergy hg‖ := by
  filter_upwards [ae_all_iff.mpr (fun n =>
    Tone.complex_direction hg ti (TopologicalSpace.denseSeq (CVec m) n))] with ω h
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  exact (TopologicalSpace.denseRange_denseSeq (CVec m)).induction_on
    (p := fun b => ‖response hg ω b‖ ≤ ‖onEnergy hg‖ * ‖b‖) z
    (isClosed_le (response hg ω).continuous.norm (continuous_const.mul continuous_norm)) h

/-- Parseval gives the converse for any representing matrix function. -/
theorem norm_le_of_response_bound (hg : GainSq G a) {H : Ω → CVec m →L[ℂ] CVec l}
    (rep : Represents (embed l) (embed m) hg H)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ᵐ ω ∂μ, ‖H ω‖ ≤ b) : ‖onEnergy hg‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro w
  apply le_of_sq_le_sq _ (mul_nonneg hb (norm_nonneg _))
  rw [mul_pow,← parseval (embed l),← parseval (embed m),← integral_const_mul]
  have hi : Integrable (fun ω => ‖dtft (embed m) w ω‖^2) μ :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp (dtft (embed m) w)) (by decide)
  have ho : Integrable (fun ω => ‖dtft (embed l) (onEnergy hg w) ω‖^2) μ :=
    MemLp.integrable_norm_pow (p := 2)
      (by simpa using Lp.memLp (dtft (embed l) (onEnergy hg w))) (by decide)
  apply integral_mono_ae ho (hi.const_mul _)
  filter_upwards [h,rep w] with ω hω hw
  change dtft (embed l) (onEnergy hg w) ω = _ at hw
  rw [hw,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((H ω).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hω (norm_nonneg _))) 2

/-- Equality on the real unit impulses determines a complex-linear response. -/
theorem represents_unique (hg : GainSq G a) {H : Ω → CVec m →L[ℂ] CVec l}
    (rep : Represents (embed l) (embed m) hg H) :
    H =ᵐ[μ] response hg := by
  filter_upwards [ae_all_iff.mpr (fun i : Fin m => rep (impulse 0 (unitVec i))),
    ae_all_iff.mpr (fun i : Fin m => impulse_dtft (unitVec i))] with ω ho hi
  apply ContinuousLinearMap.ext
  intro z
  have he : z = ∑ i, z i • embed m (unitVec i) := by
    have hu (i : Fin m) : embed m (unitVec i) = EuclideanSpace.basisFun (Fin m) ℂ i := by
      apply PiLp.ext
      intro r
      simp [embed,unitVec,PiLp.single_apply]
      split <;> simp
    simpa [hu] using ((EuclideanSpace.basisFun (Fin m) ℂ).sum_repr z).symm
  rw [response_apply]
  conv => lhs; rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← hi i,← ho i]
  rfl

/-- The boundary norm, used below only for essentially bounded responses. -/
def hInfNorm (H : Ω → CVec m →L[ℂ] CVec l) : ℝ := essSup (fun ω => ‖H ω‖) μ

/-- The upper-bound formulation avoids any ambiguity about the real-valued
essential supremum for a function that is unbounded. -/
theorem gain_iff_response_bound (hg : GainSq G a) (ti : TimeInvariant G)
    {H : Ω → CVec m →L[ℂ] CVec l} (rep : Represents (embed l) (embed m) hg H)
    (b : ℝ) : ‖onEnergy hg‖ ≤ b ↔ ∀ᵐ ω ∂μ, ‖H ω‖ ≤ b := by
  constructor
  · intro hb
    filter_upwards [represents_unique hg rep,response_bound hg ti] with ω h h'
    rw [h]
    exact h'.trans hb
  · intro h
    obtain ⟨ω,hω⟩ := h.exists
    exact norm_le_of_response_bound hg rep ((norm_nonneg _).trans hω) h

/-- The induced norm on real right-sided sequences is the essential
supremum of the complex matrix operator norm on the unit circle. -/
theorem hInfNorm_eq (hg : GainSq G a) (ti : TimeInvariant G)
    {H : Ω → CVec m →L[ℂ] CVec l} (rep : Represents (embed l) (embed m) hg H) :
    hInfNorm H = ‖onEnergy hg‖ := by
  have h := (gain_iff_response_bound hg ti rep _).mp (le_refl _)
  have lower : IsBoundedUnder (· ≥ ·) (ae μ) (fun ω => ‖H ω‖) :=
    ⟨0, show ∀ᵐ ω ∂μ, 0 ≤ ‖H ω‖ from Eventually.of_forall fun ω => norm_nonneg (H ω)⟩
  have upper : IsBoundedUnder (· ≤ ·) (ae μ) (fun ω => ‖H ω‖) := ⟨_,h⟩
  exact le_antisymm (essSup_le_of_ae_le _ h lower.isCoboundedUnder_le)
    ((gain_iff_response_bound hg ti rep _).mpr (ae_le_essSup upper))

theorem lti_hInfNorm (hg : GainSq G a) (ti : TimeInvariant G) :
    hInfNorm (response hg) = ‖onEnergy hg‖ :=
  hInfNorm_eq hg ti (lti_represents hg ti)

theorem convolution_hInfNorm (A : ℕ → Coeff l m)
    (ha : Summable (fun r => ‖realTap (A r)‖)) :
    hInfNorm (seriesResponse A) = ‖onEnergy (convolution_gain A ha)‖ :=
  hInfNorm_eq _ (convolution_ti A) (convolution_represents A ha)

/-- For nonnegative γ, the same sharp bound works for every finite
horizon and every unrestricted input. GainSq takes the squared gain. -/
theorem gainSq_iff_hInfNorm_le (hg : GainSq G a) (ti : TimeInvariant G)
    {H : Ω → CVec m →L[ℂ] CVec l} (rep : Represents (embed l) (embed m) hg H)
    {γ : ℝ} (hγ : 0 ≤ γ) : GainSq G (γ^2) ↔ hInfNorm H ≤ γ := by
  rw [hInfNorm_eq hg ti rep]
  constructor
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ hγ
    intro w
    apply le_of_sq_le_sq _ (mul_nonneg hγ (norm_nonneg _))
    rw [mul_pow]
    have hw := (bounded_iff_norm w _).mpr (le_refl _)
    exact (bounded_iff_norm (onEnergy hg w) _).mp (fun N =>
      (h.2 w N).trans (mul_le_mul_of_nonneg_left (hw N) (sq_nonneg _)))
  · intro h
    refine ⟨sq_nonneg _, fun w N => ((Tone.exact_gain hg).2 w N).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (by rw [← prefix_sq]; positivity)

end DiscreteIQC
