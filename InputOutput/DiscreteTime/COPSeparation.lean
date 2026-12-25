module
public import InputOutput.DiscreteTime.COPIntersection
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology InnerProductSpace
variable {N : ℕ} {h : Sig}

/-- Pointwise strict test at a fixed length on the unit input. -/
def WindowTest (h : Sig) (N : ℕ) := ∃ M : Block N, M.transpose = M ∧ Certificate M ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ ω, density M (wave h N ω) ≤ -ε

theorem represent (f : StrongDual ℝ (Moment N)) :
    ∃ M : Block N, M.transpose = M ∧ ∀ z : Moment N,
      (∀ i j, z (i,j) = z (j,i)) → pairing M z = f z := by
  let A := fun i j : Idx N => f (Pi.basisFun ℝ (Idx N × Idx N) (i,j))
  refine ⟨Matrix.of (fun i j => (A i j + A j i)/2),?_,?_⟩
  · ext i j; simp [add_comm]
  intro z hz
  have eq : (∑ i, ∑ j, A i j * z (i,j)) = f z := by
    have e := congrArg f ((Pi.basisFun ℝ (Idx N × Idx N)).sum_repr z)
    rw [map_sum,Fintype.sum_prod_type] at e
    simpa only [map_smul,Pi.basisFun_repr,smul_eq_mul,A,mul_comm] using e
  have eq' : (∑ i, ∑ j, A j i * z (i,j)) = f z := by
    rw [sum_comm,← eq]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hz i j]
  change (∑ i, ∑ j, (A i j + A j i)/2 * z (i,j)) = _
  simp only [div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,eq,eq']
  ring

theorem separate (hh : Summable fun i => ‖h i‖)
    (hz : (0 : Moment N) ∉ convexHull ℝ (atoms h N)) : WindowTest h N := by
  obtain ⟨f,u,hf,hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (compact_hull (compact_atoms hh N)).isClosed hz
  rw [map_zero] at hf
  obtain ⟨M,hm,hr⟩ := represent f
  refine ⟨M,hm,(full_iff M).mp ?_,u,hf,?_⟩
  · intro y x hk
    let z : Column N := Sum.elim y x
    have g : graphOK z := hk
    change 0 ≤ full M (z ∘ Sum.inl) (z ∘ Sum.inr)
    rw [← paired]
    by_cases e : z = 0
    · rw [e,show outer (0 : Column N) = 0 by ext; simp [outer],map_zero]
    let c := ‖z‖⁻¹
    have hs : c • z ∈ Metric.sphere (0 : Column N) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
        (show 0 < c by unfold c; positivity)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)
    have l := hsep (outer (c • z)) (subset_convexHull ℝ _
      (Or.inl ⟨_,⟨hs,graph_scale g c⟩,rfl⟩))
    rw [← hr _ (fun i j => mul_comm _ _),outer_scale,map_smul,smul_eq_mul] at l
    exact (pos_of_mul_pos_right (hf.trans l) (sq_nonneg _)).le
  intro ω
  have l := hsep (-spec h N ω) (subset_convexHull ℝ _ (Or.inr ⟨ω,rfl⟩))
  rw [map_neg,← hr _ (fun i j => real_inner_comm _ _),paired_spec] at l
  linarith

theorem window_iff (hh : Summable fun i => ‖h i‖) :
    ¬ WindowTest h N ↔ Nonempty (CPDual h N) := by
  rw [← dual_iff_cp]
  constructor
  · intro hn
    exact of_zero (Classical.byContradiction fun hz => hn (separate hh hz))
  rintro ⟨d⟩ ⟨M,_,hc,ε,he,hf⟩
  have l := sum_nonneg (s:=univ) (fun i _ => (full_iff M).mpr hc _ _ (d.graph i))
  rw [d.moment M] at l
  have r : (∑ k, d.weight k * density M (wave h N (d.freq k))) ≤ ∑ k, d.weight k * (-ε) :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hf _) (d.pos k)
  rw [← sum_mul,d.prob,one_mul] at r
  exact (not_le_of_gt (neg_neg_of_pos he)) (l.trans r)


theorem wave_scale (M : Block N) (ω : Ω) (b : ℂ) :
    density M (freqWindow (delays N) ω (H h ω b) b) =
      density M (wave h N ω) * ‖b‖^2 := by
  have eq (i : Idx N) : freqWindow (delays N) ω (H h ω b) b i = wave h N ω i * b := by
    cases i <;> simp [wave,freqWindow,H]; ring
  have ip (x y : ℂ) : ⟪x*b,y*b⟫_ℝ = ⟪x,y⟫_ℝ * ‖b‖^2 := by
    simp [Complex.inner,Complex.sq_norm,Complex.normSq_apply]
    ring
  simp only [density,eq,ip,sum_mul,mul_assoc]

theorem WindowTest.test (hw : WindowTest h N) (hn : 0 < N) : Test h := by
  obtain ⟨M,hm,hc,ε,he,hf⟩ := hw
  refine ⟨N,hn,M,hm,hc,ε,he,Eventually.of_forall fun ω b => ?_⟩
  rw [wave_scale]
  exact mul_le_mul_of_nonneg_right (hf ω) (sq_nonneg _)

theorem no_test_duals (hh : Summable fun i => ‖h i‖) (ht : ¬ Test h) :
    ∀ N : ℕ, 0 < N → Nonempty (CPDual h N) :=
  fun _ hn => (window_iff hh).mp fun hw => ht (hw.test hn)

end DiscreteIQC.IO.Recovery
