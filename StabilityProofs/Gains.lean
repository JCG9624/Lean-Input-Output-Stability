import StabilityProofs.SharpPrefix
noncomputable section
namespace DiscreteIQC.IO.Gap
open OZF Periodic Recovery Finset Filter
open scoped Topology
set_option maxHeartbeats 1400000
variable {h : Sig} (hh : Summable fun j => ‖h j‖) {p : ℕ} [NeZero p] {c r : ℝ}

def gains (h : Sig) : Set ℝ := {a | 0 ≤ a ∧ ∀ n, Prefix h n (a^2)}
def beta (h : Sig) := (sInf (gains h))⁻¹
lemma bn (h : Sig) : 0 ≤ beta h := inv_nonneg.mpr (Real.sInf_nonneg fun _ a => a.1)
lemma pos {a : ℝ} (ha : a ∈ gains h) : 0 < a := by
  refine ha.1.lt_of_ne ?_
  intro e
  have q := ha.2 1 id ⟨rfl,monotone_id,by simp [Monotone]⟩ (fun _ => 1)
  norm_num [← e,sq] at q
lemma bounded (h : Sig) : BddBelow (gains h) := ⟨0,fun _ a => a.1⟩
lemma least (ne : (gains h).Nonempty) : IsLeast (gains h) (sInf (gains h)) := by
  have cl : IsClosed (gains h) := by
    change IsClosed ({a : ℝ | 0 ≤ a} ∩ {a | ∀ n, Prefix h n (a^2)})
    unfold Prefix
    refine IsClosed.inter (isClosed_le continuous_const continuous_id) ?_
    rw [Set.ofPred_forall]; apply isClosed_iInter; intro n
    rw [Set.ofPred_forall]; apply isClosed_iInter; intro φ
    rw [Set.ofPred_forall]; apply isClosed_iInter; intro sl
    rw [Set.ofPred_forall]; apply isClosed_iInter; intro s
    exact isClosed_le continuous_const (by fun_prop)
  exact ⟨cl.csInf_mem ne (bounded h),fun _ m => csInf_le (bounded h) m⟩
lemma stable (h : Sig) : Robust h ↔ (gains h).Nonempty := by
  constructor
  · rintro ⟨g,hg,w⟩
    exact ⟨Real.sqrt g,Real.sqrt_nonneg _,by rwa [Real.sq_sqrt hg.le]⟩
  · rintro ⟨a,m⟩
    exact ⟨a^2,sq_pos_of_pos (pos m),m.2⟩
lemma stable_beta (h : Sig) : Robust h ↔ 0 < beta h := by
  rw [stable]
  constructor
  · exact fun ne => inv_pos.mpr (pos (least ne).1)
  · contrapose!
    simp [beta]
    intro e; simp [e]
end DiscreteIQC.IO.Gap
