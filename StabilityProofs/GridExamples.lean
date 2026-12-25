import StabilityProofs.Theorem6
import Mathlib.Tactic.FinCases
noncomputable section
namespace DiscreteIQC.IO.Grid
open OZF Finset Periodic Recovery
open scoped Fin.NatCast ComplexConjugate Real InnerProductSpace
set_option maxHeartbeats 1200000
variable {p N : ℕ} [NeZero p] {h : Sig}

namespace Example

def negDelay : Sig := fun j => if j = 1 then -1 else 0

theorem summable : Summable fun i => ‖negDelay i‖ := by
  apply summable_of_ne_finset_zero (s:={1})
  intro i hi
  simp only [mem_singleton] at hi
  simp [negDelay,hi]

theorem act (y : Vec p) (i : Fin p) :
    circ negDelay summable p y i = -y (i-1) := by
  change ∑' j : ℕ, negDelay j * y (i - (j:Fin p)) = _
  rw [tsum_eq_single 1]
  · simp [negDelay]
  intro j hj
  simp [negDelay,hj]

def alt (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem two : Supported negDelay 2 2 := by
  have t : Solution negDelay summable 2 1 := by
    refine ⟨id,alt,⟨rfl,fun a b h => ⟨sub_nonneg.mpr h,by simp⟩⟩,?_,?_⟩
    · apply (positive_sq alt).mpr
      intro e
      have a := congrFun e 0
      simp [alt] at a
    intro i
    rw [act]
    fin_cases i <;> norm_num [alt]
  simpa using (theorem6 summable zero_lt_one).mpr t

theorem one : ¬ Supported negDelay 1 1 := by
  intro d
  obtain ⟨y,x,g,z,e⟩ := extract_orbit summable d
  have v := g (0 : Fin 1).succ 0
  rw [anchor_succ,anchor_succ,anchor_zero,anchor_zero,sub_zero,sub_zero] at v
  have q := congrFun e 0
  rw [Pi.add_apply,act,Subsingleton.elim ((0:Fin 1)-1) 0] at q
  simp [sq] at z
  nlinarith [congrArg (fun r : ℝ => y 0 * r) q]

theorem margin : kAS negDelay ≤ 1 := by
  apply upper summable zero_lt_one (by simp [negDelay]) (p:=2)
  simpa using two

end Example
end DiscreteIQC.IO.Grid
