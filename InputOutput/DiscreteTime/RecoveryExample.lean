module
public import InputOutput.DiscreteTime.RecoveryCP
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology
variable {h : Sig}

/-- Unit DC gain supplies an exact certificate at every length. -/
theorem dc (hd : H h 0 1 = 1) : UnboundedDual h := by
  intro n
  refine ⟨n,le_rfl,⟨⟨1,fun _ _ => 1,fun _ _ => 0,?_,1,fun _ => 0,fun _ => 1,
    fun _ => zero_le_one,by simp,?_⟩⟩⟩
  · intro _ i j
    have az (k : Fin (n+1)) : anchor (fun _ => 0 : Vec n) k = 0 := by
      cases k using Fin.cases <;> simp
    simp [az]
  intro M
  have ph : phase 0 = 1 := by simp [phase]
  simp only [Fin.sum_univ_one,one_mul,hd,full,quad,dotProduct,Matrix.mulVec,density,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  cases i <;> cases j <;> simp [freqWindow,ph]

def unitDelay : Sig := fun i => if i = 1 then 1 else 0

theorem delayDual : UnboundedDual unitDelay := by
  apply dc
  have ph : phase 0 = 1 := by simp [phase]
  have eq : response unitDelay 0 = 1 := by
    unfold response
    rw [tsum_eq_single 1]
    · simp [unitDelay,ph]
    intro j hj
    simp [unitDelay,hj]
  simp [H,eq]

theorem delaySummable : Summable fun i => ‖unitDelay i‖ := by
  apply summable_of_ne_finset_zero (s:={1})
  intro i hi
  simp only [mem_singleton] at hi
  simp [unitDelay,hi]

theorem delayCP : ∀ m : ℕ, ∃ N ≥ m, Nonempty (CPDual ((1:ℝ) • unitDelay) N) := by
  rw [one_smul]
  intro m
  obtain ⟨N,l,c⟩ := delayDual m
  exact ⟨N,l,dual_iff_cp.mp c⟩

end DiscreteIQC.IO.Recovery
