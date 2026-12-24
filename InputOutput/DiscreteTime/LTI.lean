module
public import InputOutput.DiscreteTime.FIR

/-! # Frequency representation of finite-gain discrete-time LTI plants -/
@[expose] public noncomputable section
namespace DiscreteIQC
open MeasureTheory Filter Topology
variable {l m : ℕ} {a : ℝ} {G : Signal (RVec m) →ₗ[ℝ] Signal (RVec l)}

def TimeInvariant (G : Signal (RVec m) →ₗ[ℝ] Signal (RVec l)) : Prop :=
  ∀ x, G (delay _ x) = delay _ (G x)

def onEnergy (hg : GainSq G a) : Seq₂ (RVec m) →L[ℝ] Seq₂ (RVec l) :=
  LinearMap.mkContinuous
    { toFun := hg.restrict₂
      map_add' := by intro x y; apply lp.ext; exact map_add G _ _
      map_smul' := by intro t x; apply lp.ext; exact map_smul G t _ }
    _ hg.norm_bound

def impulse (n : ℕ) (u : RVec m) : Seq₂ (RVec m) := lp.single 2 n u

def unitVec (i : Fin m) : RVec m := EuclideanSpace.basisFun (Fin m) ℝ i

def response (hg : GainSq G a) (ω : Ω) : CVec m →L[ℂ] CVec l :=
  ((EuclideanSpace.basisFun (Fin m) ℂ).toBasis.constr ℂ
    (fun i => dtft (embed l) (onEnergy hg (impulse 0 (unitVec i))) ω)).toContinuousLinearMap

theorem response_apply (hg : GainSq G a) (ω : Ω) (z : CVec m) :
    response hg ω z = ∑ i, z i • dtft (embed l) (onEnergy hg (impulse 0 (unitVec i))) ω := by
  simp [response]

theorem impulse_expand (u : RVec m) :
    impulse 0 u = ∑ i, u i • impulse 0 (unitVec i) := by
  have h : u = ∑ i, u i • unitVec i := by
    simpa [unitVec] using ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr u).symm
  apply lp.ext
  rw [lp.coeFn_sum]
  funext n
  by_cases hn : n = 0
  · subst n
    simpa [impulse, Finset.sum_apply] using h
  · simp [impulse, Finset.sum_apply, hn]

theorem impulse_dtft (u : RVec m) :
    ∀ᵐ ω ∂μ, dtft (embed m) (impulse 0 u) ω = embed m u := by
  have h := (dtft_series (embed m) (impulse 0 u)).unique
    (hasSum_sum_of_ne_finset_zero (s := {0}) (by
      intro b hb
      simp only [Finset.mem_singleton] at hb
      rw [impulse, lp.single_apply_ne _ _ _ hb, map_zero]
      apply Lp.ext
      filter_upwards [wave_ae b (0 : CVec m)] with ω hw
      simp [hw]))
  simp [impulse] at h
  unfold impulse
  rw [h]
  filter_upwards [wave_ae 0 (embed m u)] with ω hw
  simp [hw]

theorem response_impulse (hg : GainSq G a) (u : RVec m) :
    ∀ᵐ ω ∂μ, dtft (embed l) (onEnergy hg (impulse 0 u)) ω =
        response hg ω (embed m u) := by
  let f := fun i : Fin m => dtft (embed l) (onEnergy hg (impulse 0 (unitVec i)))
  rw [impulse_expand u, map_sum, map_sum]
  simp only [map_smul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => u i • f i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (u i) (f i))] with ω hs ht
  rw [response_apply, hs, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [ht i, Pi.smul_apply]
  apply PiLp.ext
  intro r
  change u i • (f i ω) r = (u i : ℂ) * (f i ω) r
  simp [Complex.real_smul]

theorem impulse_succ (n : ℕ) (u : RVec m) :
    impulse (n+1) u = (delay_gain _).restrict₂ (impulse n u) := by
  apply lp.ext
  funext k
  change lp.single (E := fun _ : ℕ => RVec m) 2 (n+1) u k = delay _ (impulse n u) k
  cases k <;> simp [impulse, lp.single_apply, Pi.single_apply]

theorem represents_atom (hg : GainSq G a) (ti : TimeInvariant G) (n : ℕ) (u : RVec m) :
    ∀ᵐ ω ∂μ, dtft (embed l) (onEnergy hg (impulse n u)) ω =
        response hg ω (dtft (embed m) (impulse n u) ω) := by
  induction n with
  | zero =>
    filter_upwards [response_impulse hg u, impulse_dtft u] with ω ho hi
    rw [hi, ho]
  | succ n ih =>
    have eq : onEnergy hg (impulse (n+1) u) =
        (delay_gain _).restrict₂ (onEnergy hg (impulse n u)) := by
      rw [impulse_succ]
      apply lp.ext
      exact ti _
    rw [eq, impulse_succ, dtft_delay, dtft_delay]
    filter_upwards [ih, rotate_ae (dtft (embed l) (onEnergy hg (impulse n u))),
      rotate_ae (dtft (embed m) (impulse n u))] with ω h ho hi
    exact ho.trans (by rw [h]; exact (congrArg (response hg ω) hi |>.trans
      (map_smul (response hg ω) _ _)).symm)

theorem represents_prefix (hg : GainSq G a) (ti : TimeInvariant G)
    (x : Seq₂ (RVec m)) (s : Finset ℕ) :
    ∀ᵐ ω ∂μ, dtft (embed l) (onEnergy hg (∑ n ∈ s, impulse n (x n))) ω =
        response hg ω (dtft (embed m) (∑ n ∈ s, impulse n (x n)) ω) := by
  rw [map_sum, map_sum, map_sum]
  filter_upwards [Lp.coeFn_finsetSum s (fun n => dtft (embed l)
      (onEnergy hg (impulse n (x n)))),
    Lp.coeFn_finsetSum s (fun n => dtft (embed m) (impulse n (x n))),
    ae_all_iff.mpr (fun n => represents_atom hg ti n (x n))] with ω ho hi h
  rw [ho,hi,Finset.sum_apply,Finset.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun n _ => h n

/-- Two L² limits admit a common subsequence converging almost everywhere.
This avoids assuming pointwise convergence of the Fourier series. -/
theorem lti_represents (hg : GainSq G a) (ti : TimeInvariant G) :
    Represents (embed l) (embed m) hg (response hg) := by
  intro x
  let p := fun N => ∑ n ∈ Finset.range N, impulse n (x n)
  have hp : Tendsto p atTop (𝓝 x) :=
    (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x).tendsto_sum_nat
  have hi := ((dtft (embed m)).continuous.tendsto x).comp hp
  have ho := ((dtft (embed l)).continuous.tendsto _).comp
    (((onEnergy hg).continuous.tendsto x).comp hp)
  obtain ⟨r, hr, hri⟩ := (tendstoInMeasure_of_tendsto_Lp hi).exists_seq_tendsto_ae
  obtain ⟨s, hs, hso⟩ := (tendstoInMeasure_of_tendsto_Lp
    (ho.comp hr.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hri,hso,ae_all_iff.mpr
    (fun N => represents_prefix hg ti x (Finset.range N))] with ω h₁ h₂ h
  apply tendsto_nhds_unique h₂
  exact (((response hg ω).continuous.tendsto _).comp
    (h₁.comp hs.tendsto_atTop)).congr (fun i => (h (r (s i))).symm)

/-- The project uses a gain bound at every horizon. For linear maps this
already forces causality, by applying the bound to a difference. -/
theorem linear_gain_causal (hg : GainSq G a) : IsCausal G := by
  intro N x
  have hi : prefix₂ N (cut N x - x) = 0 := by
    apply lp.ext
    funext n
    by_cases hn : n < N <;> simp [prefix₂,cut,hn]
  have h := hg.2 (cut N x - x) N
  rw [← prefix_sq, ← prefix_sq, hi, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  have hz : prefix₂ N (G (cut N x) - G x) = 0 := by simpa using h
  funext n
  have e := congrArg (fun y : Seq₂ (RVec l) => y n) hz
  by_cases hn : n < N
  · simp [prefix₂,cut,hn] at e
    simpa [cut,hn] using sub_eq_zero.mp e
  · simp [cut,hn]

/-- A conventional global squared norm estimate on ℓ² suffices for a
causal map on the extended space. Only truncated inputs are needed. -/
theorem gain_of_global_bound (cg : IsCausal G) (ha : 0 ≤ a)
    (bound : ∀ x : Seq₂ (RVec m), ∃ y : Seq₂ (RVec l),
      (y : Signal (RVec l)) = G x ∧ ‖y‖^2 ≤ a * ‖x‖^2) : GainSq G a := by
  refine ⟨ha, fun x N => ?_⟩
  obtain ⟨y,hy,hb⟩ := bound (prefix₂ N x)
  rw [prefix_sq] at hb
  have h := (bounded_iff_norm y _).mpr hb N
  rw [hy] at h
  change en _ (G (cut N x)) N ≤ _ at h
  have he : en (energy (RVec l)) (G (cut N x)) N = en (energy (RVec l)) (G x) N := by
    simpa only [en_cut,Nat.min_self] using congrArg
      (fun z => en (energy (RVec l)) z N) (cg N x)
  rwa [he] at h

/-- Finite-gain LTI plants require no absolute summability assumption. -/
theorem lti_iqc (hg : GainSq G a) (ti : TimeInvariant G) {D : Signal (RVec l) → Signal (RVec m)} {d ε : ℝ}
    (P : Multiplier (Blocks (CVec l) (CVec m)))
    (hd : GainSq D d) (cd : IsCausal D) (he : 0 < ε)
    (iqc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v : Seq₂ (RVec l),
      0 ≤ ∫ ω, let z := WithLp.toLp 2
                 (dtft (embed l) v ω, dtft (embed m) (t • hd.restrict₂ v) ω);
               P.density ω z z ∂μ)
    (fdi : ∀ᵐ ω ∂μ, ∀ b : CVec m, let z := WithLp.toLp 2 (response hg ω b,b);
                                  P.density ω z z ≤ -ε * ‖b‖^2)
    (wp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → WellPosed (residual (G ∘ D) t)) :
    ∃ K : ℝ, Nonempty (ClosedLoop G D K) :=
  classical_iqc (embed l) (embed m) hg (response hg)
    P hd (linear_gain_causal hg) cd he (lti_represents hg ti) iqc fdi wp

section Convolution
variable (A : ℕ → Coeff l m)

def convolution : Signal (RVec m) →ₗ[ℝ] Signal (RVec l) where
  toFun x n := matrixFIR (Finset.range (n+1)) A x n
  map_add' x y := by funext n; simp
  map_smul' t x := by funext n; simp

theorem convolution_apply (x : Signal (RVec m)) (n : ℕ) :
    convolution A x n = ∑ r ∈ Finset.range (n+1), realTap (A r) (x (n-r)) := by
  change matrixFIR _ _ _ _ = _
  rw [matrixFIR,fir_apply]
  apply Finset.sum_congr rfl
  intro i hi
  exact ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem convolution_ti : TimeInvariant (convolution A) := by
  intro x
  funext n
  cases n with
  | zero => simp [convolution_apply]
  | succ n =>
    rw [delay_succ,convolution_apply,convolution_apply,Finset.sum_range_succ]
    simp only [Nat.sub_self,delay_zero,map_zero,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.succ_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),delay_succ]

theorem convolution_gain (ha : Summable (fun r => ‖realTap (A r)‖)) :
    GainSq (convolution A) ((∑' r, ‖realTap (A r)‖)^2) := by
  refine ⟨sq_nonneg _, fun x N => ?_⟩
  have he : en (energy (RVec l)) (convolution A x) N =
      en (energy (RVec l)) (matrixFIR (Finset.range N) A x) N := by
    rw [en_eq_sum,en_eq_sum]
    apply Finset.sum_congr rfl
    intro n hn
    congr 2
    change matrixFIR (Finset.range (n+1)) A x n = _
    rw [matrixFIR,matrixFIR,fir_apply,fir_apply]
    apply Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hn))
    intro i _ hi
    exact ite_eq_right (fun h => hi (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
  rw [he]
  refine ((matrixFIR_gain (Finset.range N) A).2 x N).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by rw [← prefix_sq]; positivity)
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (ha.sum_le_tsum _ (fun _ _ => norm_nonneg _)) 2

theorem convolution_impulse (u : RVec m) (n : ℕ) :
    convolution A (impulse 0 u) n = realTap (A n) u := by
  rw [convolution_apply,Finset.sum_range_succ]
  have h : ∑ i ∈ Finset.range n, realTap (A i) (impulse 0 u (n-i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [impulse, Nat.ne_of_gt (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))]
  rw [h,zero_add,Nat.sub_self]
  simp [impulse]

def columnSeries (ω : Ω) (u : RVec m) :=
  ∑' n, phase ω ^ n • embed l (realTap (A n) u)

def seriesResponse (ω : Ω) : CVec m →L[ℂ] CVec l :=
  ((EuclideanSpace.basisFun (Fin m) ℂ).toBasis.constr ℂ
    (fun i => columnSeries A ω (unitVec i))).toContinuousLinearMap

variable (ha : Summable (fun r => ‖realTap (A r)‖))
include ha

theorem column_hasSum (ω : Ω) (u : RVec m) :
    HasSum (fun n => phase ω ^ n • embed l (realTap (A n) u)) (columnSeries A ω u) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (ha.mul_right ‖u‖)
  intro n
  rw [norm_smul,norm_pow,phase_norm,one_pow,one_mul,LinearIsometry.norm_map]
  exact (realTap (A n)).le_opNorm u

theorem seriesResponse_hasSum (ω : Ω) (z : CVec m) :
    HasSum (fun n => phase ω ^ n • complexTap (A n) z) (seriesResponse A ω z) := by
  have he : z = ∑ i, z i • embed m (unitVec i) := by
    have hu (i : Fin m) : embed m (unitVec i) = EuclideanSpace.basisFun (Fin m) ℂ i := by
      apply PiLp.ext
      intro r
      simp [embed,unitVec,PiLp.single_apply]
      split <;> simp
    simpa [hu] using ((EuclideanSpace.basisFun (Fin m) ℂ).sum_repr z).symm
  have hs := hasSum_sum (s := Finset.univ) (fun i _ =>
    (column_hasSum A ha ω (unitVec i)).const_smul (z i))
  have eq (n : ℕ) : phase ω ^ n • complexTap (A n) z =
      ∑ i, z i • phase ω ^ n • embed l (realTap (A n) (unitVec i)) := by
    conv => lhs; rw [he,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,tap_compat,smul_comm]
  simpa [eq,seriesResponse] using hs

theorem column_ae (u : RVec m) :
    ∀ᵐ ω ∂μ, dtft (embed l) (onEnergy (convolution_gain A ha) (impulse 0 u)) ω =
        columnSeries A ω u := by
  let y := onEnergy (convolution_gain A ha) (impulse 0 u)
  let f := fun n => wave n (embed l (y n))
  obtain ⟨r, hr, h⟩ := (tendstoInMeasure_of_tendsto_Lp
    (dtft_series (embed l) y).tendsto_sum_nat).exists_seq_tendsto_ae
  filter_upwards [h,ae_all_iff.mpr (fun N => Lp.coeFn_finsetSum (Finset.range N) f),
    ae_all_iff.mpr (fun n => wave_ae n (embed l (y n)))] with ω ht hs hw
  apply tendsto_nhds_unique ht
  apply ((column_hasSum A ha ω u).tendsto_sum_nat.comp hr.tendsto_atTop).congr
  intro i
  change (∑ n ∈ Finset.range (r i), _) = (∑ n ∈ Finset.range (r i), f n) ω
  rw [hs, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro n hn
  clear hn
  unfold f
  rw [hw, show y n = realTap (A n) u from convolution_impulse A u n]
  have hp : fourier (-(n : ℤ)) ω = phase ω ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, neg_add, fourier_add, ih, pow_succ]
      rfl
  rw [hp]

theorem convolution_represents :
    Represents (embed l) (embed m) (convolution_gain A ha) (seriesResponse A) := by
  intro x
  filter_upwards [lti_represents (convolution_gain A ha) (convolution_ti A) x,
    ae_all_iff.mpr (fun i : Fin m => column_ae A ha (unitVec i))] with ω h hc
  rw [h,response_apply]
  simp [hc,seriesResponse]

theorem convolution_iqc {D : Signal (RVec l) → Signal (RVec m)} {d ε : ℝ}
    (P : Multiplier (Blocks (CVec l) (CVec m)))
    (hd : GainSq D d) (cd : IsCausal D) (he : 0 < ε)
    (iqc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v : Seq₂ (RVec l),
      0 ≤ ∫ ω, let z := WithLp.toLp 2
                 (dtft (embed l) v ω, dtft (embed m) (t • hd.restrict₂ v) ω);
               P.density ω z z ∂μ)
    (fdi : ∀ᵐ ω ∂μ, ∀ b : CVec m, let z := WithLp.toLp 2 (seriesResponse A ω b,b);
                                  P.density ω z z ≤ -ε * ‖b‖^2)
    (wp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → WellPosed (residual (convolution A ∘ D) t)) :
    ∃ K : ℝ, Nonempty (ClosedLoop (convolution A) D K) :=
  classical_iqc (embed l) (embed m) (convolution_gain A ha) (seriesResponse A)
    P hd (linear_gain_causal (convolution_gain A ha)) cd he
    (convolution_represents A ha) iqc fdi wp

end Convolution
end DiscreteIQC
