import StabilityProofs.Peak.Recurrence
import StabilityProofs.COPMargin
import Mathlib.Tactic.FinCases
noncomputable section
namespace Peak.G1
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset
open Andrey (delta den num)
set_option maxHeartbeats 2200000

def A := den delta
def B := num delta
theorem ea : Ends A 3 := by
  intro i hi
  simp [A,den,Andrey.lag,delta,show i ≠ 0 by omega,show i-1 ≠ 0 by omega,show i-2 ≠ 0 by omega]
theorem eb : Ends B 3 := by
  intro i hi
  simp [B,num,Andrey.lag,delta,show i-1 ≠ 0 by omega,show i-2 ≠ 0 by omega]

theorem unit (y : Sig) : conv delta y = y := by
  funext t
  rw [conv_eval,sum_eq_single 0]
  · simp [delta]
  · intro i _ hi; simp [delta,hi]
  simp

theorem transfer : conv A Andrey.impulse = B := by
  rw [← show den Andrey.impulse = B from Andrey.impulse_den]
  funext t
  rw [conv_eval]
  simp only [A,den,add_mul,mul_assoc,sum_add_distrib,← mul_sum,Andrey.conv_lag,unit]
  rw [← conv_eval,unit]

theorem comm (a b : Sig) : conv a b = conv b a := by
  funext t
  rw [conv_eval,conv_eval,← sum_range_reflect (fun i => a i * b (t-i)) (t+1)]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show t+1-1 = t by omega,show t-(t-i) = i by omega,mul_comm]

def F (i : ℕ) := (1/10:ℝ)*delta i + (-3/145:ℝ)*Andrey.lag delta i 1 +
  (-21/145:ℝ)*Andrey.impulse i + (9/290:ℝ)*Andrey.lag Andrey.impulse i 1

theorem inverse : StableInverse A := by
  refine ⟨F,?_,?_⟩
  · have d : Summable delta := summable_of_ne_finset_zero (s:={0}) fun i hi => by
      simp [delta,show i ≠ 0 by simpa using hi]
    have v {y : Sig} (l : Summable y) : Summable fun i => Andrey.lag y i 1 := by
      rw [← summable_nat_add_iff 1]
      simpa using l
    have u := Andrey.summable_impulse.of_norm
    exact (((d.mul_left (1/10:ℝ)).add ((v d).mul_left (-3/145:ℝ))).add
      (u.mul_left (-21/145:ℝ)) |>.add ((v u).mul_left (9/290:ℝ))).norm
  funext t
  have q : conv Andrey.impulse A = B := (comm _ _).trans transfer
  rw [conv_eval]
  simp only [F,add_mul,mul_assoc,sum_add_distrib,← mul_sum,Andrey.conv_lag,q,unit]
  rw [← conv_eval,← conv_eval,unit,q]
  match t with
  | 0 | 1 | 2 | 3 => norm_num [A,B,den,num,Andrey.lag,delta,impulse]
  | t+4 =>
    have a : A (t+4) = 0 := ea _ (by omega)
    have b : B (t+4) = 0 := eb _ (by omega)
    simp [a,b,ea (t+3) (by omega),eb (t+3) (by omega),impulse]

theorem criterion {κ : ℝ} (hk : 0 < κ) :
    (∃ N, ¬ RecWindow A (κ • B) 2 N) ↔ κ < 73/34 :=
  (rational_iff hk Andrey.summable_impulse ea eb inverse transfer).symm.trans
    (Andrey.physical_margin hk)

theorem step (u v : Sig) (κ : ℝ) (i : ℕ) :
    part A u i 3 = part (κ • B) v i 3 ↔
    10*u i + 18*u (i+1) + 9*u (i+2) = 11*(κ*v (i+1)) + 6*(κ*v (i+2)) := by
  norm_num [part,sum_range_succ,A,B,den,num,Andrey.lag,delta]
  constructor <;> intro h <;> linarith

def eight : Vec 8 := ![1,-1,8/9,-2/3,28/81,4/81,-352/729,664/729]

theorem eight_ok (κ : ℝ) : RecWindow A (κ • B) 2 7 := by
  refine ⟨eight,0,⟨rfl,?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> norm_num [eight,Matrix.cons_val]
  · intro i j
    have z (k : Fin 9) : anchor (0 : Vec 8) k = 0 := by cases k using Fin.cases <;> simp
    rw [z,z];simp
  intro i hi
  rw [step]
  have hi5 : i ≤ 5 := by omega
  interval_cases i <;> norm_num [pad,eight,Matrix.cons_val]

theorem nine_excludes {κ : ℝ} (hk : 0 < κ) (h : κ < 73/34) :
    ¬ RecWindow A (κ • B) 2 8 := by
  rintro ⟨u,v,b,r⟩
  have c := padBox b
  obtain ⟨φ,hf,e⟩ := c.2.1.realize c.2.2
  let ix (i : Fin 10) : ℕ := if i.val = 9 then 9 else 8-i.val
  let s (i : Fin 10) := pad u (ix i)
  let y (i : Fin 10) := κ*pad v (ix i)
  have p (j : ℕ) (hj : j ≤ 6) := (step _ _ _ j).mp (r j (by omega))
  have a : s 9 = 0 := padEnd u 9 le_rfl
  have d : y 9 = 0 := mul_eq_zero_of_right _ (padEnd v 9 le_rfl)
  have z : s 8 = 1 := c.1
  refine Andrey.nineSample s y κ h a d ?_ (p 6 le_rfl) (p 5 (by decide))
    (p 4 (by decide)) (p 3 (by decide)) (p 2 (by decide)) (p 1 (by decide))
    (p 0 (by decide)) (by rw [z];norm_num) (fun i => by rw [z];exact c.2.2 (ix i))
  intro i j l
  have ey (k) : y k = κ * φ (s k) := congrArg (κ * ·) (e (ix k)).symm
  rw [ey,ey,← mul_sub]
  have q : s i - φ (s i) ≤ s j - φ (s j) := hf.2.2 l
  exact ⟨mul_le_mul_of_nonneg_left (hf.2.1 l) hk.le,
    mul_le_mul_of_nonneg_left (by linarith) hk.le⟩

/-- Exact classification at every positive slope and every positive window length.
N counts the samples strictly before the terminal one. -/
theorem classification {κ : ℝ} (hk : 0 < κ) (N : ℕ) :
    (¬ RecWindow A (κ • B) 2 N) ↔ κ < 73/34 ∧ 9 ≤ N+1 := by
  constructor
  · intro w
    refine ⟨(criterion hk).mp ⟨N,w⟩,?_⟩
    by_contra! l
    exact w (shorter (by omega) (eight_ok κ))
  rintro ⟨l,n⟩ w
  exact nine_excludes hk l (shorter (by omega) w)
end Peak.G1
