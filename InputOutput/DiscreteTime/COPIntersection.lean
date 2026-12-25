module
public import InputOutput.DiscreteTime.COPMoments
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology InnerProductSpace
variable {N : ℕ} {h : Sig}

theorem split_atom {a : Moment N} (ha : a ∈ atoms h N) {w : ℝ} (hw : 0 < w) :
    ∃ (z : Column N) (ω : Ω) (b : ℝ), graphOK z ∧ 0 ≤ b ∧
      (b = 0 → z ≠ 0) ∧ w • a = outer z - b • spec h N ω := by
  rcases ha with ⟨z,⟨hz,hg⟩,rfl⟩|⟨ω,rfl⟩
  · refine ⟨Real.sqrt w • z,0,0,graph_scale hg _,le_rfl,?_,?_⟩
    · intro _
      apply smul_ne_zero (Real.sqrt_pos.mpr hw).ne'
      intro e
      simp [e] at hz
    rw [outer_scale,Real.sq_sqrt hw.le,zero_smul,sub_zero]
  refine ⟨0,ω,w,?_,hw.le,fun e => (hw.ne' e).elim,?_⟩
  · have eq (k : Fin (N+1)) : anchor (fun _ => 0 : Vec N) k = 0 := by
      cases k using Fin.cases <;> simp
    intro i j
    change 0 ≤ (anchor (0 : Vec N) i-anchor 0 j)*(anchor (0 : Vec N) i-anchor 0 j)
    simp [show (0 : Vec N) = fun _ => 0 from rfl,eq]
  rw [show outer (0 : Column N) = 0 by ext; simp [outer],zero_sub,smul_neg]

/-- Zero in the signed hull gives a genuine spectral probability measure.
A graph-only combination cannot vanish, by its diagonal entries. -/
theorem of_zero (hz : (0 : Moment N) ∈ convexHull ℝ (atoms h N)) :
    Nonempty (Dual h N) := by
  obtain ⟨n,_,w,a,hw,hs,ha,he⟩ := finite_mix hz
  choose z ω b hg hb hn eq using fun i => split_atom (ha i) (hw i)
  have bal : ∑ i, outer (z i) = ∑ i, b i • spec h N (ω i) := by
    simp_rw [eq] at he
    rw [sum_sub_distrib] at he; exact sub_eq_zero.mp he
  let B := ∑ i, b i
  have hp : 0 < B := by
    by_contra! hle
    have zero : ∀ i, b i = 0 := fun i => le_antisymm
      ((single_le_sum (fun j _ => hb j) (mem_univ i)).trans hle) (hb i)
    simp only [zero,zero_smul,sum_const_zero] at bal
    obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j, w j) ≠ 0 by rw [hs]; norm_num)
    apply hn i (zero i)
    funext k
    have diag := congrFun bal (k,k)
    rw [Finset.sum_apply] at diag
    change (∑ j, z j k * z j k) = 0 at diag
    have l := single_le_sum (f:=fun j => z j k*z j k)
      (fun j _ => mul_self_nonneg _) (mem_univ i)
    change z i k = 0
    nlinarith
  let c := Real.sqrt B⁻¹
  let Z := fun i => c • z i
  refine ⟨⟨n,fun i => Z i ∘ Sum.inl,fun i => Z i ∘ Sum.inr,
    fun i => graph_scale (hg i) _,n,ω,fun i => B⁻¹*b i,
    fun i => mul_nonneg (by positivity) (hb i),?_,?_⟩⟩
  · rw [← mul_sum]; exact inv_mul_cancel₀ hp.ne'
  intro M
  have val := congrArg (pairing M) bal
  simp only [map_sum,map_smul,smul_eq_mul,paired_spec] at val
  simp only [← paired,Z,outer_scale,map_smul,smul_eq_mul,← mul_sum,
    show c^2 = B⁻¹ from Real.sq_sqrt (by positivity),val]
  simp only [wave,mul_assoc,mul_sum]

end DiscreteIQC.IO.Recovery
