module
public import InputOutput.DiscreteTime.Converse
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DiscreteIQC.Converse
open OZF Finset Filter
variable {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] (G : Plant E)

def changeBasis (T : E ≃ₗ[ℝ] U) : Plant U where
  A := T.toLinearMap.comp (G.A.comp T.symm.toLinearMap)
  B := T G.B
  C := G.C.comp T.symm.toLinearMap
  b := G.b
  pos := G.pos

theorem pred_change (T : E ≃ₗ[ℝ] U) {n : ℕ} (y : Vec (n+1)) (i : Fin (n+1)) :
    pred (changeBasis G T) y i = T (pred G y i) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => rw [pred_succ,pred_succ,ih]; simp [nextState,changeBasis]

theorem robust_change (T : E ≃ₗ[ℝ] U) (hr : Robust G) : Robust (changeBasis G T) := by
  obtain ⟨g,hg,h⟩ := hr
  refine ⟨g,hg,?_⟩
  intro n φ hp s
  dsimp only
  simp only [pred_change]
  simp only [changeBasis,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact h n φ hp s

theorem pullback (T : E ≃ₗ[ℝ] U) (ht : ∀ a, ‖a‖^2 ≤ ‖T a‖^2)
    (hf : Feasible (changeBasis G T)) : Feasible G := by
  obtain ⟨n,M,hm,hc,V,hv,ε,H,hε,hH,h⟩ := hf
  let S : State E n →ₗ[ℝ] State U n := T.toLinearMap.prodMap LinearMap.id
  refine ⟨n,M,hm,hc,V.comp S,fun s => hv (S s),ε,H,hε,hH,?_⟩
  intro a x y u w
  have k := h (T a) x y u w
  simp only [QuadraticMap.comp_apply,S,LinearMap.prodMap_apply,LinearMap.id_apply,
    LinearEquiv.coe_coe,nextState,out,changeBasis,LinearMap.comp_apply,
    LinearEquiv.symm_apply_apply,map_add,map_smul] at k ⊢
  linarith only [k,mul_le_mul_of_nonneg_left (ht a) hε.le]

def orbit (m : ℕ) : E →ₗ[ℝ] PiLp 2 (fun _ : Fin (m+1) => E) :=
  (WithLp.linearEquiv 2 ℝ (Fin (m+1) → E)).symm.toLinearMap.comp
    (LinearMap.pi fun i => G.A ^ i.val)

theorem orbit_sq (m : ℕ) (a : E) :
    ‖orbit G m a‖^2 = ∑ i : Fin (m+1), ‖(G.A ^ i.val) a‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ _

theorem orbit_inj (m : ℕ) : Function.Injective (orbit G m) := by
  intro x y h
  have e := congrArg (fun z : PiLp 2 (fun _ : Fin (m+1) => E) => z.ofLp 0) h
  change (G.A ^ 0) x = (G.A ^ 0) y at e
  simpa using e

def liftState (m : ℕ) := LinearEquiv.ofInjective (orbit G m) (orbit_inj G m)

theorem lift_lower (m : ℕ) (x : E) : ‖x‖^2 ≤ ‖liftState G m x‖^2 := by
  change _ ≤ ‖orbit G m x‖^2
  rw [orbit_sq,Fin.sum_univ_succ]
  simpa using (le_add_of_nonneg_right (a:=‖x‖^2)
    (sum_nonneg (s:=univ) fun i : Fin m => fun _ => sq_nonneg ‖(G.A ^ i.succ.val) x‖))

theorem shift_sq (m : ℕ) (x : E) :
    ‖liftState G m (G.A x)‖^2 - ‖liftState G m x‖^2 = ‖(G.A ^ (m+1)) x‖^2 - ‖x‖^2 := by
  change ‖orbit G m (G.A x)‖^2 - ‖orbit G m x‖^2 = _
  rw [orbit_sq,orbit_sq]
  have h := telescope (fun i : Fin (m+2) => ‖(G.A ^ i.val) x‖^2)
  simp only [sum_sub_distrib,Fin.val_castSucc,Fin.val_succ,Fin.val_zero,Fin.val_last,
    pow_zero,one_apply_eq_self] at h
  simp only [pow_succ,mul_apply_eq_comp] at h ⊢
  linarith

variable [FiniteDimensional ℝ E]

theorem power_iff (m : ℕ) {c : ℝ} (hc : c < 1)
    (ha : ∀ x, ‖(G.A ^ (m+1)) x‖^2 ≤ c*‖x‖^2) : Robust G ↔ Feasible G := by
  let T := liftState G m
  let K := ‖T.toLinearMap.toContinuousLinearMap‖^2 + 1
  have hk : 0 < K := by unfold K; positivity
  let a := (1-c)/K
  have hpos : 0 < a := div_pos (by linarith) hk
  have h : ∀ z, ‖(changeBasis G T).A z‖^2 ≤ (1-a)*‖z‖^2 := by
    intro z
    obtain ⟨x,rfl⟩ := T.surjective z
    simp only [changeBasis,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    have ht : ‖T x‖^2 ≤ K * ‖x‖^2 := by
      have he := pow_le_pow_left₀ (norm_nonneg _) (T.toLinearMap.toContinuousLinearMap.le_opNorm x) 2
      rw [mul_pow] at he
      unfold K
      exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    have he := mul_le_mul_of_nonneg_left ht hpos.le
    rw [← mul_assoc,show a*K = 1-c from div_mul_cancel₀ _ hk.ne'] at he
    have hs : ‖T (G.A x)‖^2 - ‖T x‖^2 = _ := shift_sq G m x
    linarith only [hs,ha x,he]
  exact ⟨fun hr => pullback G T (lift_lower G m)
    ((contractive_iff (by linarith : 1-a < 1) h).mp (robust_change G T hr)),sufficient⟩

/-- The complex transpose, acting on complex-valued real-linear covectors. -/
def transposeC : (E →L[ℝ] ℂ) →L[ℂ] (E →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    ({ toFun := fun f => f.comp G.A.toContinuousLinearMap
       map_add' := by intro f g; rfl
       map_smul' := by intro c f; rfl } :
       (E →L[ℝ] ℂ) →ₗ[ℂ] (E →L[ℝ] ℂ)) ‖G.A.toContinuousLinearMap‖
    (fun f => (f.opNorm_comp_le _).trans_eq (mul_comm _ _))

theorem transpose_pow (n : ℕ) (f : E →L[ℝ] ℂ) (x : E) :
    ((transposeC G)^n) f x = f ((G.A^n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,pow_succ,mul_apply_eq_comp]
    exact ih (G.A x)

theorem power_bound (n : ℕ) (x : E) : ‖(G.A ^ n) x‖ ≤ ‖transposeC G ^ n‖ * ‖x‖ := by
  let y := (G.A ^ n) x
  let f : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ y)
  have hf : ‖f‖ ≤ ‖y‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    simpa [f] using norm_inner_le_norm (𝕜:=ℝ) y z
  have he : ‖((transposeC G)^n) f x‖ = ‖y‖^2 := by
    rw [transpose_pow]
    change ‖((inner ℝ y y : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real,real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h := (((transposeC G)^n) f).le_opNorm x
  rw [he] at h
  have hh := h.trans (mul_le_mul_of_nonneg_right (((transposeC G)^n).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_left hf (norm_nonneg _))) (norm_nonneg _))
  by_cases hy : y = 0
  · change ‖y‖ ≤ _
    rw [hy,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hy)
  change ‖y‖ * ‖y‖ ≤ _
  linarith only [hh]

def Schur := ∀ z ∈ spectrum ℂ (transposeC G), ‖z‖ < 1

theorem radius_lt_one {D : Type} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (a : D) (hs : ∀ z ∈ spectrum ℂ a, ‖z‖ < 1) : spectralRadius ℂ a < 1 := by
  by_cases h : (spectrum ℂ a).Nonempty
  · obtain ⟨z,hz,he⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty (𝕜 := ℂ) (a := a) h
    rw [← he,ENNReal.coe_lt_one_iff,← NNReal.coe_lt_one]
    exact hs z hz
  · rw [spectralRadius_eq_of_unital]
    simp [Set.not_nonempty_iff_eq_empty.mp h]

theorem power_of_schur (hs : Schur G) :
    ∃ m : ℕ, ∃ c : ℝ, c < 1 ∧ ∀ x, ‖(G.A ^ (m+1)) x‖^2 ≤ c*‖x‖^2 := by
  have h := (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius
    (transposeC G)).eventually (gt_mem_nhds (radius_lt_one (transposeC G) hs))
  obtain ⟨n,hn,hp⟩ := (h.and (eventually_gt_atTop 0)).exists
  have ht : ‖transposeC G ^ n‖ < 1 := by
    change (‖(transposeC G)^n‖₊ : ENNReal) ^ (1 / (n:ℝ)) < 1 at hn
    have hlt : (‖(transposeC G)^n‖₊ : ENNReal) < 1 := by
      by_contra! hle
      exact hn.not_ge (ENNReal.one_le_rpow hle (by positivity))
    rw [ENNReal.coe_lt_one_iff,← NNReal.coe_lt_one] at hlt
    exact hlt
  cases n with
  | zero => omega
  | succ m =>
    refine ⟨m,‖transposeC G ^ (m+1)‖^2,?_,?_⟩
    · nlinarith [norm_nonneg (transposeC G ^ (m+1))]
    · intro x
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (power_bound G (m+1) x) 2

/-- Full COP converse in the original norm, with only Schur stability of A. -/
theorem schur_iff (hs : Schur G) : Robust G ↔ Feasible G := by
  obtain ⟨m,c,hc,ha⟩ := power_of_schur G hs
  exact power_iff G m hc ha

end DiscreteIQC.Converse
