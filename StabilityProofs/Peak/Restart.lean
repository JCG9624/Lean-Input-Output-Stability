import StabilityProofs.Peak.Base
noncomputable section
namespace Peak
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset Filter
open scoped Topology
set_option maxHeartbeats 1500000
variable {h s y : Sig}
def seg (s : Sig) (a n : ℕ) := ∑ i ∈ range n, s (a+i)^2
def miss (y : Sig) (a n t j : ℕ) := if t < j then y (a+(n-1-t)+j) else 0

theorem pastLim (p : ∀ i m, |s i - part h y i m| ≤ mass h m) (i : ℕ) :
    Tendsto (part h y i) atTop (𝓝 (s i)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (mass_lim h)
    (fun _ => norm_nonneg _)
  intro m
  simp only [Real.norm_eq_abs,abs_sub_comm (part _ _ _ _)]
  exact p i m

theorem weighted (hh : Summable fun k => ‖h k‖) (v : Sig) (m) :
    (∑ j ∈ range m, h j * v j)^2 ≤ mass h 0 * ∑ j ∈ range m, |h j| * (v j)^2 := by
  have a : |∑ j ∈ range m, h j * v j| ≤ ∑ j ∈ range m, Real.sqrt |h j| *
      (Real.sqrt |h j| * |v j|) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl ?_))
    intro j _
    rw [← mul_assoc,Real.mul_self_sqrt (abs_nonneg _),abs_mul]
  refine (sq_le_sq.mpr (a.trans (le_abs_self _))).trans
    ((sum_mul_sq_le_sq_mul_sq _ (fun j => Real.sqrt |h j|)
      (fun j => Real.sqrt |h j| * |v j|)).trans ?_)
  simp only [mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs]
  exact mul_le_mul_of_nonneg_right (by linarith [mass_eq hh m,mass_nn h m])
    (sum_nonneg fun _ _ => by positivity)

theorem restart (hh : Summable fun k => ‖h k‖)
    (p : ∀ i m, |s i - part h y i m| ≤ mass h m)
    {φ : ℝ → ℝ} (e : ∀ i, φ (s i) = y i)
    {g : ℝ} (hg : 0 < g) (gain : ∀ u : Sig, ∀ n, E u n ≤ g * E (u-conv h (φ ∘ u)) n)
    (a n J : ℕ) {b B : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B)
    (low : ∀ j, j < J → ∑ t ∈ range n, miss y a n t j ^ 2 ≤ b)
    (high : ∀ j, J ≤ j → ∑ t ∈ range n, miss y a n t j ^ 2 ≤ B) :
    seg s a n ≤ g * (mass h 0 * (mass h 0 * b + mass h J * B)) := by
  let u : Sig := fun t => s (a+(n-1-t))
  let d := u-conv h (φ ∘ u)
  let f (t m : ℕ) := ∑ j ∈ range m, h j * miss y a n t j
  have lim (t) (ht : t ∈ range n) : Tendsto (f t) atTop (𝓝 (d t)) := by
    refine ((pastLim p (a+(n-1-t))).sub
      (tendsto_const_nhds (x:=conv h (φ ∘ u) t))).congr' ?_
    filter_upwards [eventually_ge_atTop (t+1)] with m hm
    rw [conv_eval,sub_eq_iff_eq_add]
    unfold part f
    rw [← sum_range_add_sum_Ico _ hm,← sum_range_add_sum_Ico (fun j => h j * miss y a n t j) hm]
    have z : ∑ j ∈ range (t+1), h j * miss y a n t j = 0 :=
      sum_eq_zero fun j hj => by simp [miss,show ¬t<j by have := mem_range.mp hj; omega]
    rw [z,zero_add,add_comm (∑ j ∈ Ico (t+1) m, h j * miss y a n t j)]
    congr 1
    · apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      have := mem_range.mp ht
      simp only [Function.comp_apply,u,e]
      rw [show a+(n-1-t)+j = a+(n-1-(t-j)) by omega]
    apply sum_congr rfl
    intro j hj
    simp [miss,show t<j from (mem_Ico.mp hj).1]
  have eq : seg s a n = E u n := by
    rw [esq]
    exact (sum_range_reflect (fun i => s (a+i)^2) n).symm
  rw [eq]
  refine (gain u n).trans (mul_le_mul_of_nonneg_left ?_ hg.le)
  change E d n ≤ _
  rw [esq]
  refine le_of_tendsto (tendsto_finsetSum (range n) (fun t ht => (lim t ht).pow 2)) ?_
  filter_upwards [eventually_ge_atTop J] with m hm
  refine le_trans (sum_le_sum fun t _ => weighted hh (miss y a n t) m) ?_
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (mass_nn h _)
  rw [← sum_range_add_sum_Ico _ hm]
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (show (∑ j ∈ range J, |h j|) ≤ mass h 0 by linarith [mass_eq hh J,mass_nn h J]) hb)
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (low _ (mem_range.mp hj)) (abs_nonneg _)
  have k : (∑ j ∈ Ico J m, |h j|) ≤ mass h J := by
    linarith [mass_eq hh m,mass_eq hh J,mass_nn h m,sum_range_add_sum_Ico (fun j => |h j|) hm]
  apply le_trans _ (mul_le_mul_of_nonneg_right k hB)
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (high _ (mem_Ico.mp hj).1) (abs_nonneg _)
end Peak
