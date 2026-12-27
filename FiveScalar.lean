import FiveWitness
import NoScalarPeriod
noncomputable section
namespace Dim.Five
open Matrix Finset DiscreteIQC.OZF
set_option maxHeartbeats 3000000

theorem response (y : V 5) (i : Fin 5) :
    10*(C *ᵥ y) i + 18*(C *ᵥ y) (prev i) + 9*(C *ᵥ y) (prev (prev i)) =
    11*y (prev i) + 6*y (prev (prev i)) := by
  have a := sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun j _ => congrArg (fun v : ℝ => v * y j) (recurrence i j))
  simpa [Matrix.mulVec,dotProduct,add_mul,mul_assoc,sum_add_distrib,← mul_sum,ite_mul] using a

theorem no_scalar : ¬ Test T 1 := by
  rw [rank_one]
  rintro ⟨y,ne,k⟩
  let x := T *ᵥ y
  let z : V 5 := (10/21:ℝ) • y
  have h : K z x := by
    have e (i : Fin 6) : anchor z i = 10/21 * anchor y i := by
      cases i using Fin.cases <;> simp [z]
    intro i j
    rw [e,e,← mul_sub,mul_assoc]
    exact mul_nonneg (by norm_num) (k i j)
  let f := interp z x
  let φ := fun a => 21/10 * f a
  have hf : Slope f := interp_slope h
  have ha : Andrey.Slope (21/10) φ := by
    refine ⟨by simp [φ,hf.1],?_⟩
    intro a b le
    have v : a-f a ≤ b-f b := hf.2.2 le
    unfold φ
    constructor <;> linarith [hf.2.1 le]
  have eq (i : Fin 5) : φ ((C *ᵥ y) i) = y i := by
    have t := interp_eq h i.succ
    simp only [anchor_succ] at t
    have e : z i + x i = (C *ᵥ y) i := by
      simp [x,z,T,L,sub_mulVec,smul_mulVec]
    rw [e] at t
    change 21/10 * interp z x ((C *ᵥ y) i) = _
    rw [t]
    change 21/10 * (10/21*y i) = _
    ring
  have hz := Andrey.no_scalar_period prev (C *ᵥ y) (by norm_num : (21:ℝ)/10 < 73/34) ha
    (fun i => by rw [eq,eq]; exact response y i)
  apply ne
  funext i
  rw [← eq i,hz,Pi.zero_apply,ha.1]
end Dim.Five
