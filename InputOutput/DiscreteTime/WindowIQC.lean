module
public import InputOutput.DiscreteTime.OZF
import Mathlib.Tactic.Ring

/-! # Repeated scalar nonlinearities on overlapping windows
Finite labels index arbitrary nonnegative delays. Prehistory is zero.
-/
@[expose] public noncomputable section
namespace DiscreteIQC.OZF
open Finset MeasureTheory
open scoped InnerProductSpace
variable {n : ℕ} {φ : ℝ → ℝ}

def memory (φ : ℝ → ℝ) (s : Signal ℝ) : Signal ℝ := φ ∘ s

theorem causal (φ : ℝ → ℝ) : IsCausal (memory φ) := by
  intro N s
  funext k
  by_cases hk : k < N <;> simp [cut,hk,memory]

theorem gain (h : Slope φ) : GainSq (memory φ) 1 := by
  refine ⟨zero_le_one, fun s N => ?_⟩
  rw [one_mul,en_eq_sum,en_eq_sum]
  apply sum_le_sum
  intro i _
  simp only [memory,Function.comp_apply,Real.norm_eq_abs,sq_abs]
  rcases le_total 0 (s i) with hsi|hsi
  · have a := h.2.1 hsi
    have b := h.2.2 hsi
    simp only [h.1] at a b
    exact pow_le_pow_left₀ a (by linarith) 2
  · have a := h.2.1 hsi
    have b := h.2.2 hsi
    simp only [h.1] at a b
    nlinarith

theorem scaled (h : Slope φ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Slope (fun s => t * φ s) := by
  refine ⟨by simp [h.1], fun _ _ hab => mul_le_mul_of_nonneg_left (h.2.1 hab) ht, ?_⟩
  intro a b hab
  have he := h.2.2 hab
  nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (h.2.1 hab))]

abbrev S := Seq₂ ℝ
abbrev Pair := S × S

def lag (d : ℕ) : S →L[ℝ] S :=
  LinearMap.mkContinuous
    { toFun := (shift_gain ℝ d).restrict₂
      map_add' := by intro x y; apply lp.ext; exact map_add (shift ℝ d) _ _
      map_smul' := by intro t x; apply lp.ext; exact map_smul (shift ℝ d) t _ }
    1 (fun w => by rw [one_mul]; exact (shift_norm d w).le)

def signalPart (i : Idx n) : Pair →L[ℝ] S :=
  Sum.elim (fun _ => ContinuousLinearMap.snd ℝ S S)
    (fun _ => ContinuousLinearMap.fst ℝ S S - ContinuousLinearMap.snd ℝ S S) i

def taps (d : Fin n → ℕ) (i : Idx n) : Pair →L[ℝ] S :=
  (lag (Sum.elim d d i)).comp (signalPart i)

def window (d : Fin n → ℕ) (z : Pair) (k : ℕ) (i : Idx n) := taps d i z k

def blockForm (d : Fin n → ℕ) (P : Block n) : Form S S :=
  ∑ i, ∑ j, P i j • (innerSL ℝ).bilinearComp (taps d i) (taps d j)

theorem quad_sum (P : Block n) (z : Idx n → ℝ) :
    quad P z = ∑ i, ∑ j, P i j * ⟪z i,z j⟫_ℝ := by
  simp only [quad,Matrix.mulVec,dotProduct,mul_sum,Real.inner_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem window_sum (d : Fin n → ℕ) (P : Block n) (v w : S) :
    HasSum (fun k => quad P (window d (v,w) k)) (Q (blockForm d P) v w) := by
  simp only [Q,blockForm,sum_apply,smul_apply,smul_eq_mul,quad_sum]
  exact hasSum_sum (fun i _ => hasSum_sum (fun j _ =>
    (lp.hasSum_inner (𝕜 := ℝ) (taps d i (v,w)) (taps d j (v,w))).mul_left (P i j)))

theorem window_graph (d : Fin n → ℕ) (h : Slope φ) {t : ℝ}
    (v : S) (k : ℕ) :
    let s : Vec n := fun i => lag (d i) v k
    let x := fun i => t * φ (s i)
    window d (v,t • (gain h).restrict₂ v) k = Sum.elim x (fun i => s i - x i) := by
  dsimp only
  funext i
  cases i with
  | inl i =>
    change shift ℝ (d i) (fun r => t * φ (v r)) k = t * φ (shift ℝ (d i) v k)
    rw [shift_apply,shift_apply]
    split <;> simp [h.1]
  | inr i =>
    change shift ℝ (d i) (fun r => v r - t * φ (v r)) k =
      shift ℝ (d i) v k - t * φ (shift ℝ (d i) v k)
    rw [shift_apply,shift_apply]
    split <;> simp [h.1]

/-- The window inequality on unrestricted sequences, before any ℓ² assumption. -/
theorem hard_prefix (d : Fin n → ℕ) {P : Block n} (hp : Certificate P)
    (h : Slope φ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (v : Signal ℝ) (N : ℕ) :
    0 ≤ ∑ k ∈ range N, full P
      (fun i => shift ℝ (d i) (t • memory φ v) k)
      (fun i => shift ℝ (d i) (v - t • memory φ v) k) := by
  apply sum_nonneg
  intro k _
  let s : Vec n := fun i => shift ℝ (d i) v k
  have hx : (fun i => shift ℝ (d i) (t • memory φ v) k) = (fun r => t * φ r) ∘ s := by
    funext i
    simp only [s,shift_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,memory]
    split <;> simp [h.1]
  have hy : (fun i => shift ℝ (d i) (v - t • memory φ v) k) =
      fun i => s i - t * φ (s i) := by
    funext i
    simp only [s,shift_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,memory,Function.comp_apply]
    split <;> simp [h.1]
  rw [hx,hy]
  exact (full_iff P).mpr hp _ _ (graph (scaled h ht ht') s)

theorem hard (d : Fin n → ℕ) {P : Block n} (hp : Certificate P)
    (h : Slope φ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (v : S) (k : ℕ) :
    0 ≤ quad P (window d (v,t • (gain h).restrict₂ v) k) := by
  rw [window_graph d h]
  exact (full_iff P).mpr hp _ _ (graph (scaled h ht ht') (fun i => lag (d i) v k))

theorem soft (d : Fin n → ℕ) {P : Block n} (hp : Certificate P)
    (h : Slope φ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (v : S) :
    0 ≤ Q (blockForm d P) v (t • (gain h).restrict₂ v) :=
  HasSum.nonneg (hard d hp h ht ht' v) (window_sum d P _ _)

variable {G : Signal ℝ →ₗ[ℝ] Signal ℝ} {a ε : ℝ}

theorem cop_feedback (d : Fin n → ℕ) {P : Block n} (hp : Certificate P)
    (h : Slope φ) (hg : GainSq G a) (cg : IsCausal G) (he : 0 < ε)
    (strict : ∀ w : S, Q (blockForm d P) (hg.restrict₂ w) w ≤ -ε * ‖w‖^2)
    (wp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → WellPosed (DiscreteIQC.residual (G ∘ memory φ) t)) :
    ∃ K : ℝ, Nonempty (ClosedLoop G (memory φ) K) :=
  feedback_iqc hg (gain h) cg (causal φ) (blockForm d P) he
    (fun _ ht ht' => soft d hp h ht ht') strict wp

abbrev FT := dtft Complex.ofRealLI

def density (P : Block n) (z : Idx n → ℂ) : ℝ :=
  ∑ i, ∑ j, P i j * ⟪z i,z j⟫_ℝ

def spectrum (d : Fin n → ℕ) (z : Pair) (ω : Ω) (i : Idx n) : ℂ :=
  FT (taps d i z) ω

theorem integrable (P : Block n) (d : Fin n → ℕ) (z : Pair) :
    Integrable (fun ω => density P (spectrum d z ω)) μ :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (L2.integrable_inner (𝕜 := ℝ) (FT (taps d i z)) (FT (taps d j z))).const_mul (P i j)

theorem parseval_block (d : Fin n → ℕ) (P : Block n) (v w : S) :
    Q (blockForm d P) v w = ∫ ω, density P (spectrum d (v,w) ω) ∂μ := by
  let z := (v,w)
  have hi (i j : Idx n) : Integrable (fun ω =>
      P i j * ⟪spectrum d z ω i,spectrum d z ω j⟫_ℝ) μ :=
    (L2.integrable_inner (𝕜 := ℝ) (FT (taps d i z)) (FT (taps d j z))).const_mul (P i j)
  unfold density
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp only [Q,blockForm,sum_apply,smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul]
  exact congrArg (fun r => P i j * r)
    ((FT.inner_map_map (taps d i z) (taps d j z)).symm.trans (L2.inner_def _ _))

/-- The block order is [x;y] = [w;v-w], with the same delays in each block. -/
def freqWindow (d : Fin n → ℕ) (ω : Ω) (v w : ℂ) : Idx n → ℂ :=
  Sum.elim (fun i => phase ω ^ d i * w) (fun i => phase ω ^ d i * (v-w))

theorem spectrum_ae (d : Fin n → ℕ) (v w : S) :
    ∀ᵐ ω ∂μ, spectrum d (v,w) ω = freqWindow d ω (FT v ω) (FT w ω) := by
  filter_upwards [ae_all_iff.mpr (fun i => dtft_shift Complex.ofRealLI (d i) w),
    ae_all_iff.mpr (fun i => dtft_shift Complex.ofRealLI (d i) (v-w)),
    Lp.coeFn_sub (FT v) (FT w)] with ω a b c
  funext i
  cases i with
  | inl i => exact a i
  | inr i =>
    have e : FT (v-w) ω = FT v ω - FT w ω := by rw [map_sub,c]; rfl
    exact (b i).trans (congrArg (fun u => phase ω ^ d i * u) e)

abbrev Response := Ω → ℂ →L[ℂ] ℂ

def StrictFDI (d : Fin n → ℕ) (P : Block n) (H : Response) (ε : ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ b : ℂ, density P (freqWindow d ω (H ω b) b) ≤ -ε * ‖b‖^2

theorem cop_frequency (d : Fin n → ℕ) {P : Block n} (hp : Certificate P)
    (h : Slope φ) (hg : GainSq G a) (cg : IsCausal G) (he : 0 < ε)
    {H : Response} (rep : Represents Complex.ofRealLI Complex.ofRealLI hg H)
    (fdi : StrictFDI d P H ε)
    (wp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → WellPosed (DiscreteIQC.residual (G ∘ memory φ) t)) :
    ∃ K : ℝ, Nonempty (ClosedLoop G (memory φ) K) := by
  apply cop_feedback d hp h hg cg he _ wp
  intro w
  rw [parseval_block,← DiscreteIQC.parseval Complex.ofRealLI w,← integral_const_mul]
  have hi : Integrable (fun ω => ‖FT w ω‖^2) μ :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp (FT w)) (by decide)
  apply integral_mono_ae (integrable _ _ _) (hi.const_mul _)
  filter_upwards [spectrum_ae d (hg.restrict₂ w) w,rep w,fdi] with ω hs hr hf
  change FT (hg.restrict₂ w) ω = H ω (FT w ω) at hr
  rw [hs,hr]
  exact hf _

theorem ozf_frequency (d : Fin n → ℕ) {M : Mat n} (hm : DHD M)
    (h : Slope φ) (hg : GainSq G a) (cg : IsCausal G) (he : 0 < ε)
    {H : Response} (rep : Represents Complex.ofRealLI Complex.ofRealLI hg H)
    (fdi : StrictFDI d (ozfBlock M) H ε)
    (wp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → WellPosed (DiscreteIQC.residual (G ∘ memory φ) t)) :
    ∃ K : ℝ, Nonempty (ClosedLoop G (memory φ) K) :=
  cop_frequency d ((ozf_cop_iff M).mpr hm) h hg cg he rep fdi wp

open scoped ComplexConjugate

theorem density_split (P : Block n) (z : Idx n → ℂ) :
    density P z = quad P (fun i => (z i).re) + quad P (fun i => (z i).im) := by
  simp only [density,quad_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [Complex.inner]
  ring

theorem density_ozf (M : Mat n) (x y : Fin n → ℂ) :
    density (ozfBlock M) (Sum.elim x y) =
      ∑ i, ∑ j, M i j * (conj (y i) * x j).re := by
  rw [density_split]
  have he (f : ℂ → ℝ) : (fun i => f (Sum.elim x y i)) = Sum.elim (fun i => f (x i)) (fun i => f (y i)) := by
    funext i; cases i <;> rfl
  rw [he Complex.re,he Complex.im]
  change full (ozfBlock M) (fun i => (x i).re) (fun i => (y i).re) +
    full (ozfBlock M) (fun i => (x i).im) (fun i => (y i).im) = _
  simp only [full_ozf,cross,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [Complex.mul_re]
  ring

/-- Scalar Laurent polynomial. For increasing delays, entries below the diagonal give advances. -/
def symbol (d : Fin n → ℕ) (M : Mat n) (ω : Ω) : ℂ :=
  ∑ i, ∑ j, (M i j : ℂ) * conj (phase ω ^ d i) * phase ω ^ d j

theorem graph_density (d : Fin n → ℕ) (M : Mat n) (ω : Ω) (A : ℂ →L[ℂ] ℂ) (b : ℂ) :
    density (ozfBlock M) (freqWindow d ω (A b) b) =
      (conj (A 1 - 1) * symbol d M ω).re * ‖b‖^2 := by
  have ha : A b - b = (A 1 - 1)*b := by
    have e : A b = b * A 1 := by simpa using map_smul A b (1:ℂ)
    rw [e]; ring
  rw [freqWindow,density_ozf,ha]
  simp only [symbol,mul_sum,Complex.re_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have left (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp
  have right (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by simp
  rw [← left, ← right, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  congr 1
  simp only [map_mul]
  ring

theorem ozf_fdi_iff (d : Fin n → ℕ) (M : Mat n) (H : Response) (ε : ℝ) :
    StrictFDI d (ozfBlock M) H ε ↔
      ∀ᵐ ω ∂μ, ε ≤ (conj (1 - H ω 1) * symbol d M ω).re := by
  have eq (ω : Ω) : (conj (H ω 1 - 1) * symbol d M ω).re =
      -(conj (1 - H ω 1) * symbol d M ω).re := by
    rw [← neg_sub 1 (H ω 1),map_neg,neg_mul,Complex.neg_re]
  constructor
  · intro h
    filter_upwards [h] with ω hw
    have hu := hw 1
    rw [graph_density,eq,norm_one,one_pow,mul_one,mul_one] at hu
    exact neg_le_neg_iff.mp hu
  · intro h
    filter_upwards [h] with ω hw
    intro b
    rw [graph_density,eq]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hw) (sq_nonneg _)

theorem ozf_scalar (d : Fin n → ℕ) {M : Mat n} (hm : DHD M)
    (h : Slope φ) (hg : GainSq G a) (cg : IsCausal G) (he : 0 < ε)
    {H : Response} (rep : Represents Complex.ofRealLI Complex.ofRealLI hg H)
    (fdi : ∀ᵐ ω ∂μ, ε ≤ (conj (1 - H ω 1) * symbol d M ω).re)
    (wp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → WellPosed (DiscreteIQC.residual (G ∘ memory φ) t)) :
    ∃ K : ℝ, Nonempty (ClosedLoop G (memory φ) K) :=
  ozf_frequency d hm h hg cg he rep ((ozf_fdi_iff _ _ _ _).mpr fdi) wp

end DiscreteIQC.OZF
