import Theorem2LMI
import InputOutput.DiscreteTime.IOConverse

/-! The same signed, strictly proper plant is used in both formulations.
The zero-state finite-section identity requires no stability assumption. -/
noncomputable section
namespace DiscreteIQC.Converse
open OZF Finset
set_option maxHeartbeats 1800000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : Plant E) {n : ℕ} {h : ℕ → ℝ} {k : ℝ}

def impulse : ℕ → ℝ
  | 0 => 0
  | j+1 => G.C ((G.A ^ j) G.B)

theorem impulse_eq (h0 : h 0 = 0) (hm : ∀ j : ℕ, h (j+1) = G.C ((G.A ^ j) G.B)) :
    h = impulse G := by
  funext i
  cases i with
  | zero => exact h0
  | succ i => exact hm i

theorem unroll (y : Vec (n+1)) (i : Fin (n+1)) :
    pred G y i = ∑ j : Fin i.val, y (IO.back i j.succ) • (G.A ^ j.val) G.B := by
  induction i using Fin.induction with
  | zero =>
    change (0 : E) = ∑ j : Fin 0, y (IO.back 0 j.succ) • (G.A ^ j.val) G.B
    simp
  | succ i ih =>
    rw [pred_succ,nextState,ih,map_sum]
    simp only [map_smul]
    erw [Fin.sum_univ_succ (fun j : Fin (i.val+1) => y (IO.back i.succ j.succ) • (G.A ^ j.val) G.B),add_comm]
    congr 1
    simp [IO.back,pow_succ',mul_apply_eq_comp]

theorem section_eq (y : Vec (n+1)) :
    IO.sectionMap (impulse G) (n+1) y = fun i => G.C (pred G y i) := by
  funext i
  change (∑ j : Fin (i.val+1), impulse G j.val * y (IO.back i j)) = _
  rw [Fin.sum_univ_succ,unroll,map_sum]
  simp only [Fin.val_zero,impulse,zero_mul,zero_add,Fin.val_succ,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem same_slope (b : G.b = 1/k) (φ : ℝ → ℝ) :
    allowed G φ ↔ Slope (fun s => φ s / k) := by
  unfold allowed
  simp only [b,one_mul,div_eq_mul_inv,mul_comm k⁻¹]

/-- No change in squared gain, including when the horizon has length zero. -/
theorem same_bound (b : G.b = 1/k) (g : ℝ) :
    (∀ n, Prefix G n g) ↔
      ∀ N : ℕ, ∀ φ : ℝ → ℝ, Slope (fun s => φ s / k) → ∀ s : Vec N,
        IO.sq (φ ∘ s) ≤ g * IO.sq (s - IO.sectionMap (impulse G) N (φ ∘ s)) := by
  constructor
  · intro a N φ hf s
    cases N with
    | zero => simp [IO.sq]
    | succ n =>
      rw [section_eq]
      exact a n φ ((same_slope G b φ).mpr hf) s
  · intro a n φ hf s
    have t := a (n+1) φ ((same_slope G b φ).mp hf) s
    rw [section_eq] at t
    exact t

theorem physical_iff_robust (b : G.b = 1/k) (h0 : h 0 = 0)
    (hm : ∀ j : ℕ, h (j+1) = G.C ((G.A ^ j) G.B)) :
    IO.Physical h k ↔ Robust G := by
  rw [impulse_eq G h0 hm,IO.Physical,Robust]
  exact exists_congr fun g => and_congr_right fun _ => (same_bound G b g).symm

end DiscreteIQC.Converse
