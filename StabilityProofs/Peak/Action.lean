import StabilityProofs.Peak.Criterion
noncomputable section
namespace Peak
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset Filter
open scoped Topology
set_option maxHeartbeats 1500000
variable {h s y : Sig}
/-- The action of a right-sided kernel on a past indexed by distance from time zero. -/
def act (h y : Sig) : Sig := fun i => ∑' j, h j * y (i+j)

theorem actSum (hh : Summable fun j => ‖h j‖) {C : ℝ} (b : ∀ i, |y i| ≤ C) (i : ℕ) :
    Summable fun j => h j * y (i+j) := by
  apply Summable.of_norm_bounded (hh.mul_right C)
  intro j
  rw [norm_mul,Real.norm_eq_abs (y _)]
  exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _)

theorem actError (hh : Summable fun j => ‖h j‖) (b : ∀ i, |y i| ≤ 1) (i m) :
    |act h y i - part h y i m| ≤ mass h m := by
  have hs := actSum hh b i
  have a := hs.sum_add_tsum_nat_add m
  unfold act part
  rw [← a,add_sub_cancel_left,← Real.norm_eq_abs]
  have k := ((summable_nat_add_iff m).mpr hs).norm
  refine (norm_tsum_le_tsum_norm k).trans (k.tsum_le_tsum ?_ ((summable_nat_add_iff m).mpr hh))
  intro j
  rw [norm_mul,Real.norm_eq_abs (y _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (b _)

theorem act_iff (hh : Summable fun j => ‖h j‖) :
    Past h ↔ ∃ p : Pair, Box p ∧ p.1 = act h p.2 := by
  constructor
  · rintro ⟨p,b,r⟩
    refine ⟨p,b,funext fun i => ?_⟩
    exact tendsto_nhds_unique (pastLim r i)
      (actSum hh (fun j => (coord (b.2.1.1 j)).trans (b.2.2 j)) i).hasSum.tendsto_sum_nat
  rintro ⟨p,b,e⟩
  refine ⟨p,b,?_⟩
  rw [e]
  exact actError hh (fun j => (coord (b.2.1.1 j)).trans (b.2.2 j))

theorem act_conv {a : Sig} (ha : Summable fun j => ‖a j‖)
    (hh : Summable fun j => ‖h j‖) {C : ℝ} (b : ∀ i, |y i| ≤ C) :
    act a (act h y) = act (conv a h) y := by
  funext i
  let F : ℕ × ℕ → ℝ := fun p => a p.1 * h p.2 * y (i+(p.1+p.2))
  have hs : Summable F := by
    apply Summable.of_norm_bounded ((summable_mul_of_summable_norm ha hh).norm.mul_right C)
    intro p
    unfold F
    rw [norm_mul,Real.norm_eq_abs (y _)]
    exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _)
  have e : act a (act h y) i = ∑' p, F p := by
    rw [hs.tsum_prod]
    unfold act
    refine tsum_congr fun j => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by simp [F,mul_assoc,Nat.add_assoc]
  let E := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A:=ℕ))
  rw [e,← E.tsum_eq F]
  apply (E.summable_iff.mpr hs).tsum_sigma.trans
  unfold act
  refine tsum_congr fun n => ?_
  rw [tsum_fintype,conv_eval,← Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => a j*h k) n,sum_mul]
  conv_rhs => rw [← sum_finset_coe]
  apply sum_congr rfl
  intro p _
  change a p.val.1 * h p.val.2 * y (i+(p.val.1+p.val.2)) = _
  rw [show p.val.1+p.val.2 = n from mem_antidiagonal.mp p.property]
end Peak
