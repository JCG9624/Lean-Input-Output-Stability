import StabilityProofs.Plant
open Finset
noncomputable section
namespace Andrey
set_option maxHeartbeats 1200000

def star : ℝ := 73/34
def ramp (s : ℝ) : ℝ := min 1 (max 0 (star*(s-722/2701)))

theorem ramp_slope {κ : ℝ} (hk : star ≤ κ) : Slope κ ramp := by
  refine ⟨by norm_num [ramp,star],?_⟩
  intro a b h
  have h1 : star*(a-722/2701) ≤ star*(b-722/2701) :=
    mul_le_mul_of_nonneg_left (by linarith) (by norm_num [star])
  have h2 := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h)
  have h3 : 0 ≤ star*(b-a) := mul_nonneg (by norm_num [star]) (sub_nonneg.mpr h)
  refine ⟨min_le_min le_rfl (max_le_max le_rfl h1),le_trans ?_ h2⟩
  have aux {u v L : ℝ} (hl : 0 ≤ L) (hb : v-u ≤ L) : min 1 v - min 1 u ≤ L := by
    rw [sub_le_iff_le_add]
    rcases le_total 1 u with e|e
    · rw [min_eq_left e]; exact (min_le_left _ _).trans (le_add_of_nonneg_left hl)
    rw [min_eq_right e]
    exact (min_le_right _ _).trans (by linarith)
  apply aux h3
  rw [sub_le_iff_le_add]
  apply max_le
  · exact add_nonneg h3 (le_max_left _ _)
  linarith only [le_max_right (0:ℝ) (star*(a-722/2701))]

def drive : Sig
  | 0 => 71406/197173
  | 1 => 0
  | 2 => 143915/197173
  | _ + 3 => 0

def cycleS (j : ℕ) : ℝ := if j = 0 then 1980/2701 else if j = 1 then 722/2701 else -1461/2701
def cycleY (j : ℕ) : ℝ := if j = 0 then 1 else 0

def input : Sig
  | 0 => 71406/197173
  | 1 => 605/2701
  | 2 => -759/2701 + 143915/197173
  | t + 3 => cycleS (t%3)

def output : Sig
  | 0 => 550/2701
  | 1 => 0
  | 2 => 1053/2701
  | t + 3 => cycleY (t%3)

theorem interp : ramp ∘ input = output := by
  funext n
  simp only [Function.comp_apply]
  match n with
  | 0 | 1 | 2 => norm_num [input,output,ramp,star]
  | t+3 =>
    simp only [input,output]
    have cases : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
    rcases cases with h|h|h <;> norm_num [h,ramp,star,cycleS,cycleY]

theorem orbit : Plant input output drive := by
  intro n
  match n with
  | 0 | 1 | 2 | 3 | 4 => norm_num [den,num,input,output,drive,lag,cycleS,cycleY]
  | t+5 =>
    change 10 * input (t+2+3) + 18*input (t+1+3) + 9*input (t+3) =
      11*output (t+1+3) + 6*output (t+3) +
      (10*drive (t+2+3) + 18*drive (t+1+3) + 9*drive (t+3))
    have cases : (t%3=0 ∧ (t+1)%3=1 ∧ (t+2)%3=2) ∨
        (t%3=1 ∧ (t+1)%3=2 ∧ (t+2)%3=0) ∨
        (t%3=2 ∧ (t+1)%3=0 ∧ (t+2)%3=1) := by omega
    rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
      norm_num [input,output,drive,cycleS,cycleY,a,b,c]

theorem actual : ramp ∘ solve ramp drive = output := by
  have h : Loop ramp drive input := by unfold Loop; rw [interp]; exact orbit
  rw [← (unique _ _ _).mp h,interp]


theorem drive_bound (N : ℕ) : energy drive N ≤ energy drive 3 := by
  rcases le_total N 3 with l|l
  · exact sum_le_sum_of_subset_of_nonneg (range_mono l) (fun _ _ _ => sq_nonneg _)
  apply le_of_eq
  symm
  apply sum_subset (range_mono l)
  intro i _ hi
  simp only [mem_range] at hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
  rw [Nat.add_comm 3 j]
  norm_num [drive]

theorem output_growth (m : ℕ) : energy output (3*m+3) = energy output 3 + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3*(m+1)+3=3*m+3+1+1+1 by omega,energy,
      sum_range_succ,sum_range_succ,sum_range_succ,← energy,ih]
    rw [show 3*m+3+1+1 = (3*m+2)+3 by omega,
        show 3*m+3+1 = (3*m+1)+3 by omega]
    have a : (3*m+2)%3=2 := by omega
    have b : (3*m+1)%3=1 := by omega
    have c : (3*m)%3=0 := by omega
    simp only [output,cycleY,a,b,c,Nat.cast_succ]
    norm_num
    ring

theorem output_unbounded (B : ℝ) : ∃ N, B < energy (ramp ∘ solve ramp drive) N := by
  obtain ⟨m,hm⟩ := exists_nat_gt (B-energy output 3)
  refine ⟨3*m+3,?_⟩
  rw [actual,output_growth]
  linarith

theorem endpoint {κ : ℝ} (hk : star ≤ κ) : ¬ Stable κ := by
  rintro ⟨g,hg,H⟩
  obtain ⟨N,hN⟩ := output_unbounded (g*energy drive 3)
  exact (not_le_of_gt hN) ((H ramp (ramp_slope hk) drive N).trans
    (mul_le_mul_of_nonneg_left (drive_bound N) hg.le))

end Andrey
