import StabilityProofs.Model
import Mathlib.Tactic.FinCases
noncomputable section
namespace Multi
open Finset

def lag (s : Sig) (t j : ℕ) := if j ≤ t then s (t-j) else 0

/-- Zero initial conditions for A(s-v) + B(y+u) = 0. -/
def Rest (P : Plant) (s y u v : Sig) (t : ℕ) :=
  let z := s-v
  let w := y+u
  P.a*z t + P.b*lag z t 1 + P.c*lag z t 2 + P.d*lag z t 3 + P.e*lag z t 4 +
   P.f*lag w t 1 + P.g*lag w t 2 + P.h*lag w t 3 = 0

def Energy (s : Sig) := ∃ B : ℝ, ∀ n, ∑ t ∈ range n, s t ^ 2 ≤ B

def Destabilises (P : Plant) (k : ℝ) (f : ℝ → ℝ) :=
  Allowed k f ∧ ∃ s y u v : Sig, (∀ i, f (s i) = y i) ∧ (∀ i, Rest P s y u v i) ∧
    Energy u ∧ Energy v ∧ ¬ Energy (y+u)

theorem pulse_energy {u : Sig} (e : ∀ t, 4 ≤ t → u t = 0) : Energy u := by
  refine ⟨∑ t ∈ range 4, u t ^ 2,fun n => ?_⟩
  rcases le_total n 4 with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => sq_nonneg _)
  rw [← sum_range_add_sum_Ico _ h,sum_eq_zero (s:=Ico 4 n)
    (fun t ht => by simp [e t (mem_Ico.mp ht).1]),add_zero]

theorem start {P : Plant} {s y u v : Sig}
    (z : ∀ t, 4 ≤ t → u t = 0) (w : ∀ t, 4 ≤ t → v t = 0)
    (h : ∀ t, t < 8 → Rest P s y u v t) (eq : ∀ t, row P s y t = 0) :
    ∀ t, Rest P s y u v t := by
  intro t
  by_cases e : t < 8
  · exact h t e
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ t by omega)
  have u0 (j) : u (i+j) = 0 := z _ (by omega)
  have v0 (j) : v (i+j) = 0 := w _ (by omega)
  rw [Nat.add_comm]
  have hi : 4 ≤ i := by omega
  simpa [Rest,lag,row,show i+4-1=i+3 by omega,show i+4-2=i+2 by omega,
    show i+4-3=i+1 by omega,w i hi,z i hi,v0,u0] using eq i

theorem divergent {p : ℕ} {y u : Sig} (hp : 0 < p) (py : Function.Periodic y p)
    (h : y 0 ≠ 0) (eu : ∀ t, 4 ≤ t → u t = 0) : ¬ Energy (y+u) := by
  rintro ⟨B,b⟩
  have m (n : ℕ) : (n:ℝ)*y 0 ^ 2 ≤ ∑ t ∈ range ((4+n)*p), (y+u) t ^ 2 := by
    induction n with
    | zero => simp only [Nat.cast_zero,zero_mul]; exact sum_nonneg fun _ _ => sq_nonneg _
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc,Nat.add_mul,one_mul,
        sum_range_add (fun t => (y+u) t ^ 2) ((4+n)*p) p]
      apply add_le_add ih
      have l : 4 ≤ (4+n)*p := by have := Nat.mul_le_mul_left (4+n) hp;omega
      have a := single_le_sum (f:=fun j => (y+u) ((4+n)*p+j)^2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr hp)
      have z : y ((4+n)*p) = y 0 := by simpa using py.nat_mul_eq (4+n)
      simpa [eu _ l,z] using a
  obtain ⟨n,hn⟩ := exists_nat_gt (B / y 0 ^ 2)
  exact (not_lt_of_ge ((m n).trans (b _))) ((div_lt_iff₀ (sq_pos_of_ne_zero h)).mp hn)

theorem clip {k : ℝ} (hk : 0 ≤ k) :
    Allowed k (fun t => max (-1) (min 1 (k*t))) := by
  constructor
  · norm_num
  intro a b l
  have u := mul_le_mul_of_nonneg_left l hk
  constructor
  · exact max_le_max le_rfl (min_le_min le_rfl u)
  simp only [max_def,min_def];split_ifs <;> linarith

theorem row_period {s y : Sig} {p : ℕ} (P : Plant) (ps : Function.Periodic s p)
    (py : Function.Periodic y p) : Function.Periodic (row P s y) p := by
  intro i
  have e (j) : i+p+j=i+j+p := by omega
  unfold row
  rw [e 4,e 3,e 2,e 1,ps,ps,ps,ps,ps,py,py,py]
end Multi
