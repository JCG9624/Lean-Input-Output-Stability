import StabilityProofs.ExactMargin
import InputOutput.DiscreteTime.IOConverse
open Finset
open DiscreteIQC.IO
noncomputable section
namespace Andrey
set_option maxHeartbeats 1200000

def impulse : Sig
  | 0 => 0
  | 1 => 11/10
  | 2 => -69/50
  | n+3 => -(18*impulse (n+2) + 9*impulse (n+1))/10

def delta (n : ℕ) : ℝ := if n = 0 then 1 else 0

theorem impulse_den : den impulse = num delta := by
  funext t
  match t with
  | 0 | 1 | 2 => norm_num [den,num,lag,impulse,delta]
  | n+3 =>
    change 10*impulse (n+3)+18*impulse (n+2)+9*impulse (n+1) =
      11*delta (n+2)+6*delta (n+1)
    rw [impulse]
    simp [delta]
    ring

theorem conv_lag (h y : Sig) (k n : ℕ) :
    (∑ i ∈ range (n+1), lag h i k * y (n-i)) = lag (conv h y) n k := by
  unfold lag
  split
  next hk =>
    rw [conv_eval,show n+1=k+(n-k+1) by omega,sum_range_add]
    have z : (∑ i ∈ range k, (if k ≤ i then h (i-k) else 0) * y (n-i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      simp [(mem_range.mp hi).not_ge]
    rw [z,zero_add]
    apply sum_congr rfl
    intro i _
    simp [Nat.sub_sub]
  next hk =>
    apply sum_eq_zero
    intro i hi
    have l := mem_range.mp hi
    simp [show ¬ k ≤ i by omega]

theorem conv_den (y : Sig) : den (conv impulse y) = num y := by
  have one : conv delta y = y := by
    funext t
    rw [conv_eval,sum_eq_single 0]
    · simp [delta]
    · intro i _ hi; simp [delta,hi]
    simp
  funext t
  have l := congrFun (congrArg (fun h => conv h y) impulse_den) t
  rw [conv_eval,conv_eval] at l
  simp only [den,num,add_mul,mul_assoc,sum_add_distrib,← mul_sum,conv_lag,one] at l
  unfold den num
  rw [conv_eval]
  exact l

theorem den_injective : Function.Injective den := by
  intro s v he
  funext t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have eq (j) (hj : 0 < j) : lag s t j = lag v t j := by
      unfold lag; split
      · exact ih _ (by omega)
      rfl
    have a := congrFun he t
    unfold den at a
    rw [eq 1 (by decide),eq 2 (by decide)] at a
    linarith

theorem transfer_iff {s y d : Sig} :
    Plant s y d ↔ s - d = conv impulse y := by
  rw [plant_iff,← funext_iff,← conv_den y]
  exact den_injective.eq_iff

def lyap (n : ℕ) := (10*impulse (n+1)+9*impulse n)^2 + 9*(impulse n)^2

theorem decay (n : ℕ) : lyap (n+1) = (9/10:ℝ)^n * lyap 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,← ih]
    unfold lyap
    rw [impulse.eq_4]
    ring

theorem summable_impulse : Summable fun i => ‖impulse i‖ := by
  rw [← summable_nat_add_iff 1]
  let r := Real.sqrt (9/10)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = 9/10 := Real.sq_sqrt (by norm_num)
  have hl : r < 1 := by nlinarith
  have hs := (summable_geometric_of_lt_one hr hl).mul_left (20:ℝ)
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ hs
  intro n
  rw [Real.norm_eq_abs]
  apply abs_le_of_sq_le_sq _ (by positivity)
  have a := decay n
  have init : lyap 1 = 261/10 := by norm_num [lyap,impulse]
  rw [init] at a
  rw [mul_pow,← pow_mul,mul_comm n 2,pow_mul,he]
  unfold lyap at a
  nlinarith only [a,
    sq_nonneg (10*impulse (n+1+1)+9*impulse (n+1)),
    show 0 ≤ (9/10:ℝ)^n by positivity]

end Andrey
