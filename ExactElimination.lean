import StabilityProofs.Peak.Recurrence
namespace FiniteCOP
open Finset
set_option maxHeartbeats 900000
/-- Affine row on the first n coordinates. At depth n the tail is ignored. -/
structure Row where
  base : ℚ
  coeff : ℕ → ℚ

def scalar (c : ℚ) : Row := ⟨c,fun _ => 0⟩
def varAt (j : ℕ) : Row := ⟨0,fun i => if i = j then 1 else 0⟩
def plus (a b : Row) : Row := ⟨a.base+b.base,fun i => a.coeff i+b.coeff i⟩
def times (c : ℚ) (a : Row) : Row := ⟨c*a.base,fun i => c*a.coeff i⟩
def minus (a b : Row) := plus a (times (-1) b)

noncomputable def val (x : ℕ → ℝ) (n : ℕ) (a : Row) : ℝ :=
  a.base + ∑ i ∈ range n, (a.coeff i : ℝ)*x i

variable {x : ℕ → ℝ} {n : ℕ}
@[simp] theorem val_scalar (c : ℚ) : val x n (scalar c) = c := by simp [val,scalar]
@[simp] theorem val_var {j : ℕ} (h : j < n) : val x n (varAt j) = x j := by
  simp [val,varAt,apply_ite Rat.cast,ite_mul,h]
@[simp] theorem val_plus (a b : Row) : val x n (plus a b) = val x n a + val x n b := by
  simp only [val,plus,Rat.cast_add,add_mul,sum_add_distrib];ring
@[simp] theorem val_times (c : ℚ) (a : Row) : val x n (times c a) = c * val x n a := by
  simp only [val,times,Rat.cast_mul,mul_add,mul_sum,mul_assoc]
@[simp] theorem val_minus (a b : Row) : val x n (minus a b) = val x n a - val x n b := by
  simp [minus,sub_eq_add_neg] 

def Satisfies (x : ℕ → ℝ) (n : ℕ) (L : List Row) := ∀ a ∈ L, 0 ≤ val x n a
def Feasible (n : ℕ) (L : List Row) := ∃ x, Satisfies x n L

def root (n : ℕ) (a : Row) := times (-(a.coeff n)⁻¹) a
def lowers (n : ℕ) (L : List Row) :=
  (L.filter fun a => decide (0 < a.coeff n)).map (root n)
def uppers (n : ℕ) (L : List Row) :=
  (L.filter fun a => decide (a.coeff n < 0)).map (root n)
def project (n : ℕ) (L : List Row) :=
  (L.filter fun a => decide (a.coeff n = 0)) ++
    (lowers n L).flatMap fun l => (uppers n L).map fun u => minus u l

theorem project_spec (x : ℕ → ℝ) (n : ℕ) (L : List Row) :
    Satisfies x n (project n L) ↔
    (∀ a ∈ L, a.coeff n = 0 → 0 ≤ val x n a) ∧
    (∀ l ∈ lowers n L, ∀ u ∈ uppers n L, val x n l ≤ val x n u) := by
  simp only [Satisfies,project,List.mem_append,or_imp,forall_and]
  apply and_congr
  · simp
  constructor
  · intro h l hl u hu
    have k := h _ (List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨u,hu,rfl⟩⟩)
    simpa only [val_minus,sub_nonneg] using k
  intro h a ha
  obtain ⟨l,hl,t⟩ := List.mem_flatMap.mp ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp t
  rw [val_minus,sub_nonneg];exact h l hl u hu

theorem between (f : Row → ℝ) (L U : List Row)
    (h : ∀ l ∈ L, ∀ u ∈ U, f l ≤ f u) :
    ∃ t : ℝ, (∀ l ∈ L, f l ≤ t) ∧ (∀ u ∈ U, t ≤ f u) := by
  induction L with
  | nil =>
    induction U with
    | nil => exact ⟨0,by simp⟩
    | cons u us ih =>
      obtain ⟨t,_,ht⟩ := ih (by simp)
      exact ⟨min (f u) t,by simp,fun a ha => by
        rcases List.mem_cons.mp ha with rfl|b
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ht a b)⟩
  | cons l ls ih =>
    obtain ⟨t,lo,hi⟩ := ih (fun a ha => h a (by simp [ha]))
    refine ⟨max (f l) t,?_,fun u hu => max_le (h l (by simp) u hu) (hi u hu)⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|b
    · exact le_max_left _ _
    exact (lo a b).trans (le_max_right _ _)

lemma lower_iff (a : Row) (ha : 0 < a.coeff n) (t : ℝ) :
    val x n (root n a) ≤ t ↔ 0 ≤ val x n a + (a.coeff n:ℝ)*t := by
  have c : (0:ℝ) < a.coeff n := by exact_mod_cast ha
  rw [root,val_times,Rat.cast_neg,Rat.cast_inv,neg_mul,neg_le,
    le_inv_mul_iff₀ c]
  constructor <;> intro h <;> linarith

lemma upper_iff (a : Row) (ha : a.coeff n < 0) (t : ℝ) :
    t ≤ val x n (root n a) ↔ 0 ≤ val x n a + (a.coeff n:ℝ)*t := by
  have c : (a.coeff n:ℝ) < 0 := by exact_mod_cast ha
  rw [root,val_times,Rat.cast_neg,Rat.cast_inv,← inv_neg,le_inv_mul_iff₀ (neg_pos.mpr c)]
  constructor <;> intro h <;> linarith

lemma step_val (a : Row) : val x (n+1) a = val x n a + (a.coeff n:ℝ)*x n := by
  simp [val,sum_range_succ,add_assoc]

theorem eliminate (n : ℕ) (L : List Row) :
    Feasible (n+1) L ↔ Feasible n (project n L) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,(project_spec ..).mpr ⟨?_,?_⟩⟩
    · intro a ha e
      simpa [step_val,e] using h a ha
    intro l hl u hu
    simp only [lowers,uppers,List.mem_map,List.mem_filter,decide_eq_true_eq] at hl hu
    obtain ⟨a,⟨ha,c⟩,rfl⟩ := hl
    obtain ⟨b,⟨hb,d⟩,rfl⟩ := hu
    exact ((lower_iff a c (x n)).mpr (by rw [← step_val];exact h a ha)).trans
      ((upper_iff b d (x n)).mpr (by rw [← step_val];exact h b hb))
  rintro ⟨x,h⟩
  obtain ⟨z,p⟩ := (project_spec ..).mp h
  obtain ⟨t,l,u⟩ := between _ _ _ p
  let y := Function.update x n t
  refine ⟨y,?_⟩
  intro a ha
  have e : val y n a = val x n a := by
    unfold val
    congr 1
    exact sum_congr rfl fun i hi => by simp [y,Function.update_of_ne (mem_range.mp hi).ne]
  rw [step_val,e,show y n = t by simp [y]]
  rcases lt_trichotomy (a.coeff n) 0 with c|c|c
  · apply (upper_iff a c t).mp
    exact u _ (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,by simpa⟩,rfl⟩)
  · simpa [c] using z a ha c
  apply (lower_iff a c t).mp
  exact l _ (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,by simpa⟩,rfl⟩)

def feasible : ℕ → List Row → Bool
  | 0, L => L.all fun a => decide (0 ≤ a.base)
  | n+1, L => feasible n (project n L)

theorem feasible_spec (n : ℕ) (L : List Row) : feasible n L = true ↔ Feasible n L := by
  induction n generalizing L with
  | zero => simp [feasible,Feasible,Satisfies,val]
  | succ n ih => rw [feasible,ih,eliminate]
end FiniteCOP
