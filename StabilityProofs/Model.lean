import StabilityProofs.OrderDual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace Multi
open Finset
abbrev Sig := ℕ → ℝ
structure Plant where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ

def P5 : Plant := ⟨100,30,72,24,64,200,30,160⟩
def P10 : Plant := ⟨10000,-12000,8856,-12696,7840,12600,728,11880⟩
def k5 : ℝ := 4604189/10000000
def l5 : ℝ := 4604188/10000000
def k10 : ℝ := 24576187919624/55095796362919

def row (P : Plant) (s y : Sig) (i : ℕ) :=
  P.a*s (i+4) + P.b*s (i+3) + P.c*s (i+2) + P.d*s (i+1) + P.e*s i +
  P.f*y (i+3) + P.g*y (i+2) + P.h*y (i+1)

def Cycle (P : Plant) (p : ℕ) (k : ℝ) :=
  ∃ (φ : ℝ → ℝ) (s y : Sig), Allowed k φ ∧ Function.Periodic s p ∧
  Function.Periodic y p ∧ (∀ t, φ (s t) = y t) ∧ (∀ t, row P s y t = 0) ∧ ∃ i, y i ≠ 0

def Regular (P : Plant) := 0 < P.a + P.b + P.c + P.d + P.e ∧ 0 < P.f + P.g + P.h

variable {p : ℕ} {s y : Sig} {k : ℝ} {P : Plant} {φ : ℝ → ℝ}

theorem per_sum (hp : Function.Periodic s p) (j : ℕ) :
    ∑ i ∈ range p, s (i+j) = ∑ i ∈ range p, s i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := (sum_range_succ (fun i => s (i+j)) p).symm.trans
      (sum_range_succ' (fun i => s (i+j)) p)
    simp only [zero_add,show p+j=j+p by omega,hp j,show ∀ i, i+1+j=i+(j+1) by intros;omega] at a
    exact (add_right_cancel a.symm).trans ih

theorem varying_out (r : Regular P) (hf : Allowed k φ) (ps : Function.Periodic s p)
    (py : Function.Periodic y p) (e : ∀ t, φ (s t) = y t)
    (eq : ∀ t, row P s y t = 0) (nz : ∃ i, y i ≠ 0) (hp : 0 < p) : Vary y := by
  by_contra h
  obtain ⟨i,hi⟩ := nz
  have c (t) : y t = y i := by by_contra u;exact h ⟨t,i,u⟩
  have m := sum_eq_zero (s:=range p) (f:=row P s y) (fun t _ => eq t)
  simp only [row,sum_add_distrib,← mul_sum,per_sum ps,per_sum py] at m
  let S := ∑ t ∈ range p, s t
  have l : (P.a+P.b+P.c+P.d+P.e)*S + (P.f+P.g+P.h)*((p:ℝ)*y i) = 0 := by
    have u : ∑ j ∈ range p, y j = (p:ℝ)*y i := by
      rw [sum_congr rfl (fun j (_ : j ∈ range p) => c j)]; simp
    rw [u] at m
    unfold S;linarith
  rcases lt_or_gt_of_ne hi with v|v
  · have a : S ≤ 0 := by
      apply sum_nonpos
      intro t _
      by_contra! b
      have d := (hf.2 _ _ b.le).1
      rw [hf.1,e,c t] at d
      exact v.not_ge d
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos r.1.le a)
      (mul_neg_of_pos_of_neg r.2 (mul_neg_of_pos_of_neg (by positivity) v))).ne l
  have a : 0 ≤ S := by
    apply sum_nonneg
    intro t _
    by_contra! b
    have d := (hf.2 _ _ b.le).1
    rw [hf.1,e,c t] at d
    exact v.not_ge d
  exact (add_pos_of_nonneg_of_pos (mul_nonneg r.1.le a)
    (mul_pos r.2 (mul_pos (by positivity) v))).ne' l

def Split (strict : Bool) (x y : Sig) := ∀ i j,
  (y j ≤ y i ∧ (if strict then x j < x i else x j ≤ x i)) ∨ (y i ≤ y j ∧ x i ≤ x j)

def Data (P : Plant) (p : ℕ) (a b : ℝ) (strict : Bool) :=
  ∃ x y : Sig, Function.Periodic x p ∧ Function.Periodic y p ∧
  (∀ i, row P (fun j => x j+b*y j) (fun j => a*y j) i = 0) ∧
  Split strict x y ∧ (∀ i, y 0 ≤ y i ∧ x 0 ≤ x i) ∧
  0 < ∑ i ∈ range p, (y i-y 0)

theorem reduce_cycle (r : Regular P) (hp : 0 < p) (w : Cycle P p k)
    {a b : ℝ} {strict : Bool} (hb : 0 < b) (l : b*k ≤ a)
    (sl : strict = true → b*k < a) : Data P p a b strict := by
  obtain ⟨f,u,v,hf,pu,pv,eq,rec',nz⟩ := w
  have hv := varying_out r hf pu pv eq rec' nz hp
  obtain ⟨m,_,hm⟩ := exists_min_image (range p) u (nonempty_range_iff.mpr hp.ne')
  let s : Sig := fun t => u (m+t)
  let y : Sig := fun t => v (m+t)
  let x : Sig := fun t => a*s t-b*y t
  have ps : Function.Periodic s p := fun i => by simp only [s,← Nat.add_assoc,pu _]
  have py : Function.Periodic y p := fun i => by simp only [y,← Nat.add_assoc,pv _]
  have e (i) : f (s i) = y i := eq _
  have cmp (i j) (h : s i ≤ s j) : y i ≤ y j ∧ x i ≤ x j := by
    obtain ⟨c,d⟩ := hf.2 _ _ h
    rw [e,e] at c d
    exact ⟨c,by unfold x; linarith only [mul_le_mul_of_nonneg_left d hb.le,
      mul_le_mul_of_nonneg_right l (sub_nonneg.mpr h)]⟩
  have mn (i) : y 0 ≤ y i ∧ x 0 ≤ x i := by
    apply cmp
    have z := hm ((m+i)%p) (mem_range.mpr (Nat.mod_lt _ hp))
    rwa [pu.map_mod_nat] at z
  refine ⟨x,y,fun i => by simp only [x,ps i,py i],py,?_,?_,mn,?_⟩
  · intro i
    have t := rec' (m+i)
    simp only [row,Nat.add_assoc] at t
    simp only [row,x,s,y]
    linear_combination a*t
  · intro i j
    rcases le_or_gt (s i) (s j) with h|h
    · exact Or.inr (cmp i j h)
    refine Or.inl ⟨(cmp j i h.le).1,?_⟩
    split
    next t =>
      have z := (hf.2 _ _ h.le).2
      rw [e,e] at z
      unfold x
      linarith only [mul_le_mul_of_nonneg_left z hb.le,
        mul_lt_mul_of_pos_right (sl t) (sub_pos.mpr h)]
    exact (cmp j i h.le).2
  apply sum_pos' (fun i _ => sub_nonneg.mpr (mn i).1)
  by_contra! z
  have a0 (i) : v i = y 0 := by
    let j := (i+m*p-m)%p
    have h : m ≤ i+m*p := by have := Nat.mul_le_mul_left m hp; omega
    have a1 : y j = v i := by
      unfold j
      rw [py.map_mod_nat]
      unfold y
      rw [Nat.add_sub_of_le h]
      simpa using pv.nat_mul m i
    rw [← a1]
    exact le_antisymm (sub_nonpos.mp (z j (mem_range.mpr (Nat.mod_lt _ hp)))) (mn j).1
  obtain ⟨i,j,h⟩ := hv
  exact h ((a0 i).trans (a0 j).symm)
end Multi
