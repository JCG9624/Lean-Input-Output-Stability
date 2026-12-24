module
public import InputOutput.DiscreteTime.Feedback
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Discrete-time Fourier analysis on the circle with probability Haar measure -/
@[expose] public noncomputable section
namespace DiscreteIQC
open MeasureTheory AddCircle
open scoped InnerProductSpace Real
abbrev Ω := AddCircle (2 * π)
instance circlePositive : Fact (0 < 2 * π) := ⟨by positivity⟩
abbrev μ : Measure Ω := haarAddCircle
abbrev Spectrum (E : Type) [NormedAddCommGroup E] := Lp E 2 μ
local instance (priority := 50) toRealIP (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] :
    InnerProductSpace ℝ U := InnerProductSpace.rclikeToReal ℂ U

variable {X E : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def wave (n : ℕ) (u : E) : Spectrum E :=
  ContinuousMap.toLp 2 μ ℂ
    (⟨fun ω => fourier (-(n : ℤ)) ω • u, by fun_prop⟩ : C(Ω, E))

theorem wave_ae (n : ℕ) (u : E) :
    ⇑(wave n u) =ᵐ[μ] fun ω => fourier (-(n : ℤ)) ω • u :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) μ _

theorem wave_inner (n m : ℕ) (u v : E) :
    ⟪wave n u, wave m v⟫_ℂ = (if n = m then 1 else 0 : ℂ) * ⟪u,v⟫_ℂ := by
  have h := (orthonormal_iff_ite.mp (orthonormal_fourier (T := 2*π))) (-(n:ℤ)) (-(m:ℤ))
  simp only [neg_inj, Int.ofNat_inj] at h
  rw [← h, L2.inner_def, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [wave_ae n u, wave_ae m v, coeFn_fourierLp (T := 2*π) 2 (-(n:ℤ)),
    coeFn_fourierLp (T := 2*π) 2 (-(m:ℤ))] with ω a b c d
  rw [a,b,c,d,inner_smul_left,inner_smul_right, RCLike.inner_apply]
  ring

def mode (j : X →ₗᵢ[ℝ] E) (n : ℕ) : X →ₗᵢ[ℝ] Spectrum E where
  toFun x := wave n (j x)
  map_add' x y := by
    apply Lp.ext
    filter_upwards [wave_ae n (j (x+y)), Lp.coeFn_add (wave n (j x)) (wave n (j y)),
      wave_ae n (j x), wave_ae n (j y)] with ω a b c d
    rw [a,b,Pi.add_apply,c,d,map_add,smul_add]
  map_smul' t x := by
    apply Lp.ext
    filter_upwards [wave_ae n (j (t • x)), Lp.coeFn_smul t (wave n (j x)),
      wave_ae n (j x)] with ω a b c
    rw [RingHom.id_apply, a,b,Pi.smul_apply,c,map_smul, smul_comm t]
  norm_map' x := by
    have h := wave_inner n n (j x) (j x)
    simp only [↓reduceIte,one_mul,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
      LinearIsometry.norm_map] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)

theorem orthogonal (j : X →ₗᵢ[ℝ] E) :
    OrthogonalFamily (E := ↥(Spectrum E)) ℝ (fun _ : ℕ => X) (mode j) := by
  intro i k h x y
  rw [L2.inner_def]
  change (∫ ω, RCLike.re ⟪mode j i x ω, mode j k y ω⟫_ℂ ∂μ) = 0
  rw [integral_re (L2.integrable_inner _ _), ← L2.inner_def]
  change RCLike.re ⟪wave i (j x), wave k (j y)⟫_ℂ = 0
  simp [wave_inner, h]

variable [CompleteSpace E]
def dtft (j : X →ₗᵢ[ℝ] E) : Seq₂ X →ₗᵢ[ℝ] Spectrum E :=
  (orthogonal j).linearIsometry

theorem dtft_series (j : X →ₗᵢ[ℝ] E) (x : Seq₂ X) :
    HasSum (fun n => wave n (j (x n))) (dtft j x) :=
  (orthogonal j).hasSum_linearIsometry x

theorem parseval (j : X →ₗᵢ[ℝ] E) (x : Seq₂ X) :
    (∫ ω, ‖dtft j x ω‖^2 ∂μ) = ‖x‖^2 := by
  have h := L2.inner_def (𝕜 := ℝ) (dtft j x) (dtft j x)
  simp only [real_inner_self_eq_norm_sq, LinearIsometry.norm_map] at h
  exact h.symm

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

/-- The operator norm bound holds almost everywhere. In finite dimensions
strong measurability reduces to measurability of matrix entries up to null sets. -/
structure Multiplier (Z : Type) [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] where
  op : Ω → Z →L[ℂ] Z
  meas : AEStronglyMeasurable op μ
  M : ℝ
  nonneg : 0 ≤ M
  bound : ∀ᵐ ω ∂μ, ‖op ω‖ ≤ M
  hermitian : ∀ᵐ ω ∂μ, ∀ u v, ⟪op ω u,v⟫_ℂ = ⟪u,op ω v⟫_ℂ

namespace Multiplier
variable (P : Multiplier Z)

theorem majorant (f : Spectrum Z) :
    ∀ᵐ ω ∂μ, ‖P.op ω (f ω)‖ ≤ P.M * ‖f ω‖ := by
  filter_upwards [P.bound] with ω h
  exact ((P.op ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem mem (f : Spectrum Z) : MemLp (fun ω => P.op ω (f ω)) 2 μ := by
  apply (Lp.memLp f).of_le_mul _ (P.majorant f)
  have hc : Continuous (Function.uncurry (fun (A : Z →L[ℂ] Z) (v : Z) => A v)) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.comp_aestronglyMeasurable₂ P.meas (Lp.aestronglyMeasurable f)

def act (f : Spectrum Z) : Spectrum Z := (P.mem f).toLp _

theorem act_ae (f : Spectrum Z) :
    ⇑(P.act f) =ᵐ[μ] fun ω => P.op ω (f ω) := (P.mem f).coeFn_toLp

def mul : Spectrum Z →L[ℂ] Spectrum Z :=
  LinearMap.mkContinuous
    ({ toFun := P.act
       map_add' := by
         intro f g
         apply Lp.ext
         filter_upwards [P.act_ae (f+g), Lp.coeFn_add f g, P.act_ae f, P.act_ae g,
           Lp.coeFn_add (P.act f) (P.act g)] with ω a b c d e
         rw [a,b,e,Pi.add_apply,Pi.add_apply,c,d,map_add]
       map_smul' := by
         intro t f
         apply Lp.ext
         filter_upwards [P.act_ae (t • f), Lp.coeFn_smul t f, P.act_ae f,
           Lp.coeFn_smul t (P.act f)] with ω a b c d
         rw [RingHom.id_apply,a,b,d,Pi.smul_apply,Pi.smul_apply,c,map_smul] } :
       Spectrum Z →ₗ[ℂ] Spectrum Z)
    P.M (by
      intro f
      change ‖P.act f‖ ≤ _
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [P.act_ae f, P.majorant f] with ω a b
      rw [a]; exact b)

def density (ω : Ω) (u v : Z) : ℝ := ⟪u, P.op ω v⟫_ℝ

theorem density_re (ω : Ω) (u v : Z) :
    P.density ω u v = (⟪u, P.op ω v⟫_ℂ).re := rfl

theorem integral_pair (u v : Spectrum Z) :
    ⟪u,P.mul v⟫_ℝ = ∫ ω, P.density ω (u ω) (v ω) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [P.act_ae v] with ω h
  change ⟪u ω,P.act v ω⟫_ℝ = _
  rw [h]; rfl

theorem integrable_pair (u v : Spectrum Z) :
    Integrable (fun ω => P.density ω (u ω) (v ω)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) u (P.act v)).congr
  filter_upwards [P.act_ae v] with ω h
  rw [h]; rfl
end Multiplier

variable {Y F : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (j : X →ₗᵢ[ℝ] E) (k : Y →ₗᵢ[ℝ] F)
  (L : E →L[ℂ] Z) (R : F →L[ℂ] Z) (P : Multiplier Z)

/-- Use the two canonical injections for a stacked vector in a direct sum. -/
def stack : (Seq₂ X × Seq₂ Y) →L[ℝ] Spectrum Z :=
  (((L.compLpL 2 μ).restrictScalars ℝ).comp (dtft j).toContinuousLinearMap).coprod
    (((R.compLpL 2 μ).restrictScalars ℝ).comp (dtft k).toContinuousLinearMap)

theorem stack_ae (v : Seq₂ X) (w : Seq₂ Y) :
    ⇑(stack j k L R (v,w)) =ᵐ[μ] fun ω => L (dtft j v ω) + R (dtft k w ω) := by
  filter_upwards [L.coeFn_compLp (dtft j v), R.coeFn_compLp (dtft k w),
    Lp.coeFn_add (L.compLp (dtft j v)) (R.compLp (dtft k w))] with ω hl hr ha
  exact ha.trans (congrArg₂ (· + ·) hl hr)

def pullback : Form (Seq₂ X) (Seq₂ Y) :=
  (innerSL ℝ (E := ↥(Spectrum Z))).bilinearComp (stack j k L R)
    ((P.mul.restrictScalars ℝ).comp (stack j k L R))

def sigma (v : Seq₂ X) (w : Seq₂ Y) : ℝ :=
  ∫ ω, P.density ω (L (dtft j v ω) + R (dtft k w ω))
    (L (dtft j v ω) + R (dtft k w ω)) ∂μ

theorem pullback_eq (v : Seq₂ X) (w : Seq₂ Y) :
    Q (pullback j k L R P) v w = sigma j k L R P v w := by
  let z := stack j k L R (v,w)
  change ⟪z,P.mul z⟫_ℝ = _
  rw [P.integral_pair]
  apply integral_congr_ae
  filter_upwards [stack_ae j k L R v w] with ω h
  exact congrArg (fun u => P.density ω u u) h

theorem pullback_integral (x y : Seq₂ X × Seq₂ Y) :
    pullback j k L R P x y =
      ∫ ω, P.density ω (L (dtft j x.1 ω) + R (dtft k x.2 ω))
        (L (dtft j y.1 ω) + R (dtft k y.2 ω)) ∂μ := by
  change ⟪stack j k L R x,P.mul (stack j k L R y)⟫_ℝ = _
  rw [P.integral_pair]
  apply integral_congr_ae
  filter_upwards [stack_ae j k L R x.1 x.2, stack_ae j k L R y.1 y.2] with ω hx hy
  exact congrArg₂ (P.density ω) hx hy

theorem pullback_symmetric (x y : Seq₂ X × Seq₂ Y) :
    pullback j k L R P x y = pullback j k L R P y x := by
  rw [pullback_integral, pullback_integral]
  apply integral_congr_ae
  filter_upwards [P.hermitian] with ω h
  have aux (u v : Z) : P.density ω u v = P.density ω v u := by
    unfold Multiplier.density
    rw [real_inner_comm (P.op ω u) v, real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, h]
  exact aux _ _

variable {G : Signal Y →ₗ[ℝ] Signal X} {D : Signal X → Signal Y} {a d ε : ℝ}
  (hg : GainSq G a) (H : Ω → F →L[ℂ] E)

/-- Fourier representation of the plant on square-summable inputs. -/
def Represents : Prop := ∀ w : Seq₂ Y,
  ∀ᵐ ω ∂μ, dtft j (hg.restrict₂ w) ω = H ω (dtft k w ω)

/-- With canonical block injections this is [H;I]* Π [H;I] ≤ -ε I. -/
def FDI (ε : ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ b : F, P.density ω (L (H ω b) + R b) (L (H ω b) + R b) ≤ -ε * ‖b‖^2

theorem graph_bound (rep : Represents j k hg H) (fdi : FDI L R P H ε) (w : Seq₂ Y) :
    Q (pullback j k L R P) (hg.restrict₂ w) w ≤ -ε * ‖w‖^2 := by
  let z := stack j k L R (hg.restrict₂ w,w)
  change ⟪z,P.mul z⟫_ℝ ≤ _
  rw [P.integral_pair, ← parseval k w, ← integral_const_mul]
  have hi : Integrable (fun ω => ‖dtft k w ω‖^2) μ :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp (dtft k w)) (by decide)
  apply integral_mono_ae (P.integrable_pair z z) (hi.const_mul _)
  filter_upwards [stack_ae j k L R (hg.restrict₂ w) w, rep w, fdi] with ω hz hr hf
  change P.density ω (stack j k L R (hg.restrict₂ w,w) ω)
    (stack j k L R (hg.restrict₂ w,w) ω) ≤ _
  rw [hz,hr]
  exact hf _

/-- Frequency-domain soft IQC theorem for the two-disturbance loop. -/
theorem frequency_iqc (hd : GainSq D d) (cg : IsCausal G) (cd : IsCausal D)
    (he : 0 < ε) (rep : Represents j k hg H)
    (iqc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v, 0 ≤ sigma j k L R P v (t • hd.restrict₂ v))
    (fdi : FDI L R P H ε)
    (wp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → WellPosed (residual (G ∘ D) t)) :
    ∃ K : ℝ, Nonempty (ClosedLoop G D K) := by
  apply feedback_iqc hg hd cg cd (pullback j k L R P) he _ (graph_bound j k L R P hg H rep fdi) wp
  intro t ht ht' v
  rw [pullback_eq]
  exact iqc t ht ht' v

/-- Hilbert direct sum of the two complex frequency spaces. -/
abbrev Blocks (U V : Type) := WithLp 2 (U × V)

def topBlock (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : E →L[ℂ] Blocks E F :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ E F)

def bottomBlock (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : F →L[ℂ] Blocks E F :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ E F)

omit [CompleteSpace E] [CompleteSpace F] in
theorem blocks_eq (u : E) (v : F) :
    topBlock E F u + bottomBlock E F v = WithLp.toLp 2 (u,v) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E F).injective
  change (u,(0:F)) + ((0:E),v) = (u,v)
  simp

/-- Conventional stacked-vector statement. The multiplier acts directly on
the Hilbert sum. Its density is the real part of the Hermitian pairing. -/
theorem classical_iqc (P₀ : Multiplier (Blocks E F))
    (hd : GainSq D d) (cg : IsCausal G) (cd : IsCausal D)
    (he : 0 < ε) (rep : Represents j k hg H)
    (iqc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v : Seq₂ X,
      0 ≤ ∫ ω, let z := WithLp.toLp 2 (dtft j v ω, dtft k (t • hd.restrict₂ v) ω);
               P₀.density ω z z ∂μ)
    (fdi : ∀ᵐ ω ∂μ, ∀ b : F, let z := WithLp.toLp 2  (H ω b,b);
                              P₀.density ω z z ≤ -ε * ‖b‖^2)
    (wp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → WellPosed (residual (G ∘ D) t)) :
    ∃ K : ℝ, Nonempty (ClosedLoop G D K) := by
  apply frequency_iqc j k (topBlock E F) (bottomBlock E F) P₀ hg H hd cg cd he rep _ _ wp
  · simpa only [sigma, blocks_eq] using iqc
  · simpa only [FDI, blocks_eq] using fdi

end DiscreteIQC
