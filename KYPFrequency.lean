import KYPWindow

/-! Coordinate transformation of the COP cone and the frequency test. -/
noncomputable section
namespace DiscreteIQC.Converse.KYPLink
open OZF LMI Matrix MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 2400000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : Plant E) {n N : ℕ}

/-- First block becomes c times the second, second becomes d times the first. -/
def swapScale (N : ℕ) (c d : ℝ) : (Idx N → ℝ) →ₗ[ℝ] (Idx N → ℝ) where
  toFun z := Sum.elim (fun i => c * z (.inr i)) (fun i => d * z (.inl i))
  map_add' x y := by funext i; cases i <;> simp [mul_add]
  map_smul' a x := by funext i; cases i <;> simp [mul_left_comm]

theorem cop_change {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {M : Block N}
    (h : Certificate M) : Certificate (pull (swapScale N c d) M) := by
  apply (full_iff _).mp
  intro x y hk
  unfold full quad
  rw [pull_eval]
  apply (full_iff _).mpr h (c • y) (d • x)
  intro i j
  have sc (r : ℝ) (z : Vec N) (k : Fin (N+1)) :
      anchor (r • z) k = r * anchor z k := by cases k using Fin.cases <;> simp
  rw [sc,sc,sc,sc,← mul_sub,← mul_sub,mul_mul_mul_comm]
  exact mul_nonneg (mul_pos hc hd).le (hk.swap i j)

def converted (M : Block N) := pull (swapScale N G.b 1) M

theorem back (P : Block N) :
    converted G (pull (swapScale N 1 G.b⁻¹) P) = P := by
  let R := LinearMap.toMatrix' (swapScale N 1 G.b⁻¹)
  let T := LinearMap.toMatrix' (swapScale N G.b 1)
  have h : R * T = 1 := by
    unfold R T
    rw [← LinearMap.toMatrix'_comp]
    have cl : (swapScale N 1 G.b⁻¹).comp (swapScale N G.b 1) = LinearMap.id := by
      apply LinearMap.ext
      intro z
      funext i
      cases i <;> simp [swapScale,G.pos.ne']
    rw [cl,LinearMap.toMatrix'_id]
  change Tᵀ * (Rᵀ * P * R) * T = P
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.transpose_mul,h,transpose_one,one_mul,
    Matrix.mul_assoc,h,mul_one]

def rate (M : Block (n+1)) := (converted G M).toQuadraticForm'.comp (output G n)

def scaled := G.b⁻¹ • impulse G

def Frequency (M : Block N) := ∃ ε : ℝ, 0 < ε ∧
  OZF.StrictFDI (IO.delays N) M (IO.H (scaled G)) ε

variable [FiniteDimensional ℝ E]

theorem pointwise (hs : Schur G) (M : Block N) :
    Frequency G M ↔ ∀ ω, density M (IO.Recovery.wave (scaled G) N ω) < 0 := by
  have hh : Summable fun i => ‖scaled G i‖ := by
    simpa [scaled,norm_mul] using (impulse_summable G hs).mul_left ‖G.b⁻¹‖
  have hp : Continuous phase := (fourier (-1) : C(Ω,ℂ)).continuous
  have cw (i : Idx N) : Continuous (fun ω => IO.Recovery.wave (scaled G) N ω i) := by
    cases i with
    | inl k => exact (hp.pow _).mul continuous_const
    | inr k =>
      simp only [IO.Recovery.wave,freqWindow,Sum.elim_inr,IO.H,smul_apply,
        ContinuousLinearMap.id_apply,smul_eq_mul,mul_one]
      exact (hp.pow _).mul ((IO.Recovery.response_cont hh).sub continuous_const)
  let f := fun ω => density M (IO.Recovery.wave (scaled G) N ω)
  have cf : Continuous f := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((cw i).inner (𝕜 := ℝ) (cw j))
  constructor
  · rintro ⟨ε,he,h⟩ ω
    have ha : ∀ᵐ t ∂μ, f t ≤ -ε := by
      filter_upwards [h] with t ht
      simpa [f,IO.Recovery.wave] using ht 1
    have hc : IsClosed {t | f t ≤ -ε} := isClosed_le cf continuous_const
    have hw : f ω ≤ -ε := hc.closure_subset (Measure.dense_of_ae ha ω)
    exact hw.trans_lt (neg_neg_of_pos he)
  intro h
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cf.continuousOn
  refine ⟨-f t,neg_pos.mpr (h t),Filter.Eventually.of_forall fun ω w => ?_⟩
  rw [IO.Recovery.wave_scale,neg_neg]
  exact mul_le_mul_of_nonneg_right (ht (Set.mem_univ ω)) (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem response_scale (ω : Ω) (u v : ℝ) :
    IO.H (scaled G) ω (pair (G.b*u) (G.b*v)) =
      IO.response (impulse G) ω * pair u v := by
  have he : pair (G.b*u) (G.b*v) = (G.b:ℂ) * pair u v := by
    apply Complex.ext <;> simp [pair]
  have hr : IO.response (scaled G) ω = (G.b:ℂ)⁻¹ * IO.response (impulse G) ω := by
    unfold IO.response
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    simp [scaled,mul_assoc]
  change IO.response (scaled G) ω * pair (G.b*u) (G.b*v) = _
  rw [hr,he,mul_mul_mul_comm,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr G.pos.ne'),one_mul]

theorem identify (hs : Schur G) (M : Block (n+1)) (ω : Ω)
    {a b u v : ℝ} (hz : phase ω * pair a b = 1) {s t : State E n}
    (hx : augA G n s + augB G n u = a • s - b • t)
    (hy : augA G n t + augB G n v = b • s + a • t) :
    rate G M (s,u) + rate G M (t,v) =
    density M (IO.Recovery.wave (scaled G) (n+1) ω) * ‖pair (G.b*u) (G.b*v)‖^2 := by
  rw [update] at hx hy
  obtain ⟨x,r,l⟩ := s
  obtain ⟨y,p,q⟩ := t
  change (nextState G x u,Fin.tail (append r (out G x u)),Fin.tail (append l u)) =
    (a • x - b • y,a • r - b • p,a • l - b • q) at hx
  change (nextState G y v,Fin.tail (append p (out G y v)),Fin.tail (append q v)) =
    (b • x + a • y,b • r + a • p,b • l + a • q) at hy
  simp only [Prod.mk.injEq] at hx hy
  let w := pair (G.b*u) (G.b*v)
  let f := freqWindow (IO.delays (n+1)) ω (IO.H (scaled G) ω w) w
  let L := (swapScale (n+1) G.b 1).comp (output G n)
  have eo : IO.H (scaled G) ω w - w = pair (out G x u) (out G y v) := by
    rw [response_scale,← phasor G hs ω hz hx.1 hy.1]
    rfl
  have eq (i) : f i = pair (L ((x,r,l),u) i) (L ((y,p,q),v) i) := by
    cases i with
    | inl i =>
      change phase ω ^ IO.delays (n+1) i * w =
        pair (G.b * append l u i) (G.b * append q v i)
      have sc (j k : ℝ) : pair (G.b*j) (G.b*k) = (G.b:ℂ) * pair j k := by
        apply Complex.ext <;> simp [pair]
      unfold w
      rw [sc,sc,taps ω hz hx.2.2 hy.2.2,mul_left_comm]
    | inr i =>
      change phase ω ^ IO.delays (n+1) i * (IO.H (scaled G) ω w - w) =
        pair (1 * append r (out G x u) i) (1 * append p (out G y v) i)
      rw [one_mul,one_mul,eo,taps ω hz hx.2.1 hy.2.1]
  rw [← IO.Recovery.wave_scale]
  change _ = density M f
  rw [density_split]
  simp only [rate,converted,QuadraticMap.comp_apply,evalQ,pull_eval,eq]
  rfl
end DiscreteIQC.Converse.KYPLink
