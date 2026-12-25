import StabilityProofs.Plant
open Finset
noncomputable section
namespace Andrey
set_option maxHeartbeats 1200000

variable {κ q : ℝ} {s y d : Sig}

/-- Squared running maximum before time t, with geometric weights. -/
def store (q : ℝ) (s : Sig) (t : ℕ) :=
  (range 8).sup' (by decide) (fun j => q^j * lag s t (j+1)^2)

theorem stored (q : ℝ) (s : Sig) (t j : ℕ) (hj : j < 8) :
    q^j * lag s t (j+1)^2 ≤ store q s t :=
  le_sup' (fun k => q^k * lag s t (k+1)^2) (mem_range.mpr hj)

theorem store_nn (q : ℝ) (s : Sig) (t) : 0 ≤ store q s t := by
  have l := stored q s t 0 (by decide)
  simp only [pow_zero,one_mul] at l
  exact (sq_nonneg _).trans l

theorem store_initial (q : ℝ) (s : Sig) : store q s 0 = 0 := by
  apply le_antisymm _ (store_nn _ _ _)
  apply sup'_le
  intro j _
  simp

theorem store_output (q : ℝ) (s : Sig) (t) : s t^2 ≤ store q s (t+1) := by
  simpa using stored q s (t+1) 0 (by decide)

def cost (d : Sig) (t : ℕ) := ∑ j ∈ range 7, lag (den d) t j ^ 2

theorem cost_nn (d : Sig) (t) : 0 ≤ cost d t := sum_nonneg fun _ _ => sq_nonneg _

theorem earlier (hq : 0 < q) (s : Sig) (t j : ℕ) (hj : j < 8) :
    q^(j+1) * lag s t (j+1)^2 ≤ q*store q s t := by
  rw [pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left (stored q s t j hj) hq.le

theorem terminal (hq : 0 < q) (hq1 : q < 1) (gap : Gap κ q)
    (plant : Plant s y d) (t : ℕ) (hg : Graph κ (block s t) (block y t)) :
    s t^2 ≤ q*store q s t + cost d t / (1-q) := by
  have a := mul_nonneg hq.le (store_nn q s t)
  have b := div_nonneg (cost_nn d t) (sub_nonneg.mpr hq1.le)
  have e : block s t 8 = s t := lag_zero s t
  by_cases hz : s t = 0
  · rw [hz]; simpa using add_nonneg a b
  rcases gap _ _ hg (show block s t 8 ≠ 0 by rw [e]; exact hz) with ⟨i,l⟩|⟨i,l⟩
  · rw [e] at l
    by_cases hi : i = 9
    · simp [hi,block] at l
      nlinarith
    by_cases h8 : i = 8
    · subst i; rw [e] at l; norm_num at l
    have l8 : i.val < 8 := by omega
    rw [block,ite_eq_right hi,show 8-i.val = 7-i.val+1 by omega] at l
    exact l.le.trans ((earlier hq s t _ (by omega)).trans (le_add_of_nonneg_right b))
  rw [e,block_err plant] at l
  apply le_add_of_nonneg_of_le a
  rw [le_div_iff₀ (by linarith),mul_comm]
  exact l.le.trans (single_le_sum (f:=fun j => lag (den d) t j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr (by omega)))

theorem step_bound (hq : 0 < q) (hq1 : q < 1) (gap : Gap κ q)
    (plant : Plant s y d) (t : ℕ) (hg : Graph κ (block s t) (block y t)) :
    store q s (t+1) ≤ q*store q s t + cost d t / (1-q) := by
  apply sup'_le
  intro j hj
  rw [lag_next]
  cases j with
  | zero => simpa using terminal hq hq1 gap plant t hg
  | succ j =>
    exact (earlier hq s t j (by simp at hj; omega)).trans (le_add_of_nonneg_right
      (div_nonneg (cost_nn _ _) (sub_nonneg.mpr hq1.le)))


theorem lag_energy (s : Sig) (j N : ℕ) :
    (∑ t ∈ range N, lag s t j ^ 2) ≤ energy s N := by
  induction j generalizing N with
  | zero => simp [energy]
  | succ j ih =>
    cases N with
    | zero => simp [energy]
    | succ n =>
      rw [sum_range_succ',energy,sum_range_succ]
      simp only [lag_start,lag_next,zero_pow (by decide : 2 ≠ 0),add_zero]
      exact (ih n).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem den_energy (d : Sig) (N : ℕ) : energy (den d) N ≤ 37^2 * energy d N := by
  have l (t : ℕ) : den d t ^ 2 ≤ 37*(10*d t^2 + 18*lag d t 1 ^ 2 + 9*lag d t 2 ^ 2) := by
    unfold den
    nlinarith only [sq_nonneg (d t-lag d t 1),sq_nonneg (d t-lag d t 2),
      sq_nonneg (lag d t 1-lag d t 2)]
  apply le_trans (sum_le_sum (s:=range N) (fun t _ => l t))
  simp only [← mul_sum,sum_add_distrib]
  rw [show (∑ i ∈ range N, d i ^ 2) = energy d N from rfl]
  linarith only [lag_energy d 1 N,lag_energy d 2 N]

theorem sum_cost (d : Sig) (N : ℕ) :
    (∑ t ∈ range N, cost d t) ≤ 7*37^2*energy d N := by
  unfold cost
  rw [sum_comm]
  apply (sum_le_sum (s:=range 7) (fun j _ => (lag_energy (den d) j N).trans
    (den_energy d N))).trans
  simp [mul_assoc]

theorem prefix_bound (hq : 0 < q) (hq1 : q < 1) (gap : Gap κ q)
    (plant : Plant s y d) (hg : ∀ t, Graph κ (block s t) (block y t)) (N : ℕ) :
    energy s N ≤ (7*37^2/(1-q)^2)*energy d N := by
  let U := ∑ t ∈ range N, store q s (t+1)
  have hu : energy s N ≤ U := sum_le_sum fun t _ => store_output q s t
  have hprev : (∑ t ∈ range N, store q s t) ≤ U := by
    have eq := (sum_range_succ (store q s) N).symm.trans (sum_range_succ' (store q s) N)
    rw [store_initial,add_zero] at eq
    exact (le_add_of_nonneg_right (store_nn q s N)).trans eq.le
  have hh := sum_le_sum (s:=range N) (fun t _ => step_bound hq hq1 gap plant t (hg t))
  simp only [sum_add_distrib,← mul_sum,div_eq_mul_inv,← sum_mul] at hh
  have l : (1-q) * U ≤ (∑ t ∈ range N, cost d t)/(1-q) := by
    rw [div_eq_mul_inv]
    change U ≤ _ at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hprev hq.le]
  apply hu.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (sub_pos.mpr hq1) 2)]
  have m := (le_div_iff₀ (sub_pos.mpr hq1)).mp l
  linarith only [m,sum_cost d N]

theorem slope_energy {φ : ℝ → ℝ} (hf : Slope κ φ) (s : Sig) (N : ℕ) :
    energy (φ ∘ s) N ≤ κ^2 * energy s N := by
  unfold energy
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  rw [Function.comp_apply,← mul_pow]
  rcases le_total 0 (s t) with l|l
  · obtain ⟨a,b⟩ := hf.2 _ _ l
    rw [hf.1] at a
    rw [hf.1,sub_zero,sub_zero] at b
    exact pow_le_pow_left₀ a b _
  obtain ⟨a,b⟩ := hf.2 _ _ l
  rw [hf.1] at a
  rw [hf.1,zero_sub,zero_sub,mul_neg] at b
  simpa using pow_le_pow_left₀ (neg_nonneg.mpr a) b 2

theorem subcritical (hk : κ < 73/34) : Stable κ := by
  obtain ⟨q,hq,hq1,hg⟩ := uniform_gap hk
  let c := 7*37^2/(1-q)^2
  have hc : 0 < c := by unfold c; have := sub_pos.mpr hq1; positivity
  refine ⟨κ^2*c+1,by positivity,?_⟩
  intro φ hf d N
  let s := solve φ d
  have pl : Plant s (φ ∘ s) d := (unique φ d s).mpr rfl
  have a : energy s N ≤ c*energy d N :=
    prefix_bound hq hq1 hg pl (block_graph hf s) N
  have nn : 0 ≤ energy d N := sum_nonneg fun _ _ => sq_nonneg _
  apply (slope_energy hf s N).trans
  rw [add_mul,one_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans (le_add_of_nonneg_right nn)

end Andrey
