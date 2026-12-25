import InputOutput
/-! Two independent checks of the statement of lti_iqc.
Run from the root of Lean-Input-Output-Stability at 4d9b69e after lake build.
Use lake env lean -DwarningAsError=true IQCAudit.lean.
The plant is a unit delay and the uncertainty is scalar multiplication by d.
The recurrence proves well-posedness on unrestricted sequences for all t and d.
At d = 1 an impulse forces constant outputs, excluding every finite gain.
At d = 1/2 we instantiate lti_iqc with diag(1,-2) and strict margin 1.
-/
open DiscreteIQC MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Audit
abbrev X := RVec 1
abbrev E := CVec 1
def D (d : ℝ) (x : Signal X) := d • x
def sol (t d : ℝ) (f : Signal X) : Signal X
  | 0 => f 0
  | n+1 => f (n+1) + t • d • sol t d f n

def wp (t d : ℝ) : WellPosed (DiscreteIQC.residual (delay X ∘ D d) t) where
  solve := sol t d
  left x := by
    funext n
    induction n with
    | zero => simp [sol,DiscreteIQC.residual]
    | succ n ih => rw [sol, ih]; simp [DiscreteIQC.residual,D]
  right f := by
    funext n
    cases n <;> simp [DiscreteIQC.residual,sol,D]
  causal := by
    intro N f
    have h (n : ℕ) (hn : n < N) : sol t d (cut N f) n = sol t d f n := by
      induction n with
      | zero => simp [sol,cut,hn]
      | succ n ih => rw [sol,sol,ih (by omega)]; simp [cut,hn]
    funext n
    by_cases hn : n < N <;> simp [cut,hn,h]

theorem unstable : ¬ ∃ K : ℝ, Nonempty (ClosedLoop (delay X) (D 1) K) := by
  rintro ⟨K,⟨c⟩⟩
  let u := unitVec (0 : Fin 1)
  have hu : ‖u‖ = 1 := by simp [u,unitVec]
  let v : Signal X := fun _ => u
  let f : Signal X := fun n => if n = 0 then u else 0
  have he : v = delay X v + f := by funext n; cases n <;> simp [f,v]
  have hw : v = D 1 v + 0 := by simp [D]
  obtain ⟨h₁,h₂⟩ := c.unique f 0 v v he hw
  obtain ⟨N,hN⟩ := exists_nat_gt K
  have h := c.bound f 0 (N+1)
  rw [← h₁,← h₂] at h
  simp [en_eq_sum,f,v,hu,Finset.sum_range_succ'] at h
  linarith

def mat : Blocks E E →L[ℂ] Blocks E E :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ E E
  let i := ContinuousLinearMap.id ℂ E
  e.symm.toContinuousLinearMap.comp ((i.prodMap ((-2 : ℂ) • i)).comp e.toContinuousLinearMap)

def P : Multiplier (Blocks E E) where
  op _ := mat
  M := ‖mat‖
  meas := aestronglyMeasurable_const
  nonneg := norm_nonneg _
  bound := Filter.Eventually.of_forall fun _ => le_rfl
  hermitian := by
    refine Filter.Eventually.of_forall fun ω u v => ?_
    rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
    change ⟪u.ofLp.1,v.ofLp.1⟫_ℂ + ⟪(-2:ℂ) • u.ofLp.2,v.ofLp.2⟫_ℂ =
      _ + ⟪u.ofLp.2,(-2:ℂ) • v.ofLp.2⟫_ℂ
    simp [inner_smul_left,inner_smul_right,mat]
    left
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]

theorem density (ω : Ω) (x y : E) :
    P.density ω (WithLp.toLp 2 (x,y)) (WithLp.toLp 2 (x,y)) = ‖x‖^2 - 2*‖y‖^2 := by
  rw [Multiplier.density_re,WithLp.prod_inner_apply]
  change (⟪x,x⟫_ℂ + ⟪y,(-2 : ℂ) • y⟫_ℂ).re = _
  simp [inner_smul_right,inner_self_eq_norm_sq_to_K,sub_eq_add_neg, pow_two]

theorem dg (d : ℝ) : GainSq (D d) (d^2) := by
  refine ⟨sq_nonneg _, fun x N => ?_⟩
  simp [en_eq_sum,D,norm_smul,mul_pow,Finset.mul_sum]

theorem positive : ∃ K : ℝ, Nonempty (ClosedLoop (delay X) (D (1/2)) K) := by
  have ti : TimeInvariant (delay X) := fun _ => rfl
  have cd : IsCausal (D (1/2)) := by
    intro N x
    funext n
    by_cases hn : n < N <;> simp [cut,D,hn]
  apply lti_iqc (delay_gain X) ti P (dg (1/2)) cd zero_lt_one _ _ (fun t _ _ => wp t _)
  · intro t h₀ h₁ v
    simp only [density]
    have hi (u : Seq₂ X) : Integrable (fun ω => ‖dtft (embed 1) u ω‖^2) DiscreteIQC.μ :=
      MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp (dtft (embed 1) u)) (by decide)
    rw [integral_sub (hi v) ((hi _).const_mul _),integral_const_mul,
      DiscreteIQC.parseval,DiscreteIQC.parseval]
    have he : (dg (1/2)).restrict₂ v = (1/2:ℝ) • v := rfl
    rw [he,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₁ 2) (sq_nonneg ‖v‖)]
  · filter_upwards [represents_unique (delay_gain X) (delay_represents (embed 1))] with ω h
    intro b
    simp only [density,← h,delayResponse,smul_apply,
      ContinuousLinearMap.id_apply,norm_smul,phase_norm]
    linarith

-- Both component maps meet the open-loop assumptions even in the unstable case.
theorem components :
    GainSq (delay X) 1 ∧ TimeInvariant (delay X) ∧ GainSq (D 1) 1 ∧ IsCausal (D 1) := by
  refine ⟨delay_gain X, fun _ => rfl, by simpa using dg 1, ?_⟩
  intro N v
  funext n
  by_cases hn : n < N <;> simp [cut,D,hn]

-- At the first sample the stable loop still requires a nonzero gain bound.
theorem nonzero (K : ℝ) (c : ClosedLoop (delay X) (D (1/2)) K) : 5/4 ≤ K := by
  let u := unitVec (0 : Fin 1)
  have hu : ‖u‖ = 1 := by simp [u,unitVec]
  let f : Signal X := fun _ => u
  obtain ⟨hv,hw⟩ := c.solves f 0
  have hv0 : c.V f 0 0 = u := by rw [hv]; simp [f]
  have hw0 : c.W f 0 0 = (1/2:ℝ) • u := by rw [hw]; simp [D,hv0]
  have h := c.bound f 0 1
  simp [en_eq_sum,hv0,hw0,norm_smul,hu,f] at h
  norm_num at h
  linarith

#print axioms positive
#print axioms unstable
#print axioms wp
#print axioms components
#print axioms nonzero
end Audit
