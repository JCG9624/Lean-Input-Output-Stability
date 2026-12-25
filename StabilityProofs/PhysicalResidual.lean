import StabilityProofs.Normalized
noncomputable section
namespace DiscreteIQC.IO.Gap
open OZF Periodic Recovery Finset Filter
open scoped Topology
set_option maxHeartbeats 1400000
variable {h : Sig} (hh : Summable fun j => ‖h j‖) {p : ℕ} [NeZero p] {c r : ℝ}

variable {k : ℝ}

def residuals (p : ℕ) [NeZero p] (k : ℝ) : Set ℝ :=
  {t | ∃ y x : Vec p, K y x ∧ sq y = 1 ∧ Real.sqrt (sq (x + k⁻¹ • y - circ h hh p y)) = t}
def periodicResidual (p : ℕ) [NeZero p] (k : ℝ) := sInf (residuals hh p k)

omit [NeZero p] in
lemma right_scale (hk : 0 < k) (y x : Vec p) : K y (k • x) ↔ K y x := by
  have a (i : Fin (p+1)) : anchor (k • x) i = k * anchor x i := by
    cases i using Fin.cases <;> simp
  simp only [K,a,← mul_sub,mul_left_comm _ k,mul_nonneg_iff_of_pos_left hk]

lemma res_min (hk : 0 < k) :
    IsLeast (residuals hh p k) (rho (circ (k • h) (scaled h hh k) p) / k) := by
  let A := circ (k • h) (scaled h hh k) p
  have e (y x : Vec p) : Real.sqrt (sq (y + k • x - A y)) =
      k * Real.sqrt (sq (x + k⁻¹ • y - circ h hh p y)) := by
    have s : A y = k • circ h hh p y := by
      funext i; simp [A,circ,mul_assoc,tsum_mul_left]
    rw [s,show y + k • x - k • circ h hh p y = k • (x + k⁻¹ • y - circ h hh p y) by
      rw [smul_sub,smul_add,smul_inv_smul₀ hk.ne',add_comm],scale_sq,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hk.le]
  obtain ⟨y,x,g,u,m⟩ := (attained A).1
  constructor
  · refine ⟨y,k⁻¹ • x,(right_scale (inv_pos.mpr hk) _ _).mpr g,u,?_⟩
    rw [eq_div_iff hk.ne',mul_comm,← e,smul_inv_smul₀ hk.ne']
    exact m
  · rintro _ ⟨v,w,l,b,rfl⟩
    rw [div_le_iff₀ hk,mul_comm,← e]
    exact (attained A).2 ⟨v,k • w,(right_scale hk _ _).mpr l,b,rfl⟩

theorem residual_attained (hk : 0 < k) :
    IsLeast (residuals hh p k) (periodicResidual hh p k) := by
  unfold periodicResidual
  rw [(res_min hh hk).csInf_eq]
  exact res_min hh hk

lemma boundary_scale (h : Sig) (n : ℕ) (hk : 0 < k) :
    boundary (k • h) n = k * boundary h n := by
  have t (i : ℕ) : tailMass (k • h) i = k * tailMass h i := by
    simp [tailMass,Real.norm_of_nonneg hk.le,tsum_mul_left]
  have b : cost (k • h) n = k^2 * cost h n := by
    simp only [cost,t,mul_pow,← mul_sum]
    ring
  unfold boundary
  rw [b,mul_div_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hk.le]

lemma vanish (h : Sig) : Tendsto (boundary h) atTop (𝓝 0) := by
  have ht : Tendsto (tailMass h) atTop (𝓝 0) :=
    (tendsto_sum_nat_add (fun k => ‖h k‖)).comp (tendsto_add_atTop_nat 1)
  have t := (((ht.pow 2).cesaro).const_mul 4).sqrt
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,Real.sqrt_zero] at t
  refine t.congr fun n => ?_
  unfold boundary cost
  rw [Fin.sum_univ_eq_sum_range (fun j => tailMass h j ^ 2),div_eq_mul_inv,mul_assoc,mul_comm _ (n:ℝ)⁻¹]
end DiscreteIQC.IO.Gap
