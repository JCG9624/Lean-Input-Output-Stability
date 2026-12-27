import ExactBranches
namespace FiniteCOP
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Peak Finset
set_option maxHeartbeats 1000000

def dim (N : ℕ) := (N+1)+(N+1)
def U {N : ℕ} (i : Fin (N+1)) := varAt i.val
def V {N : ℕ} (i : Fin (N+1)) := varAt (N+1+i.val)
def X {N : ℕ} (i : Fin (N+1)) := minus (U i) (V i)
def anchored {N : ℕ} (f : Fin N → Row) : Fin (N+1) → Row := Fin.cons (scalar 0) f
noncomputable def evalVec {m : ℕ} (x : ℕ → ℝ) (n : ℕ) (f : Fin m → Row) : Vec m :=
  fun i => val x n (f i)
variable {N : ℕ} {x : ℕ → ℝ}
lemma anchor_val {m : ℕ} (n : ℕ) (f : Fin m → Row) (i : Fin (m+1)) :
    val x n (anchored f i) = anchor (evalVec x n f) i := by
  cases i using Fin.cases <;> simp [anchored,evalVec]

def comparisons (N : ℕ) :=
  each (N+2) fun i => each (N+2) fun j =>
    if i < j then agree (minus (anchored V i) (anchored V j))
      (minus (anchored X i) (anchored X j)) else .yes

lemma comparisons_spec : Holds x (dim N) (comparisons N) ↔
    K (evalVec x (dim N) V : Vec (N+1)) (evalVec x (dim N) X) := by
  simp only [comparisons,each_spec]
  constructor
  · intro h i j
    rcases lt_trichotomy i j with l|l|l
    · simpa only [ite_eq_left l,agree_spec,val_minus,anchor_val] using h i j
    · simp [l]
    have t := h j i
    rw [ite_eq_left l,agree_spec,val_minus,val_minus,anchor_val,anchor_val,anchor_val,anchor_val] at t
    rw [← neg_sub,← neg_sub (anchor (evalVec x (dim N) X) j),neg_mul_neg]
    exact t
  intro h i j
  split
  · rw [agree_spec,val_minus,val_minus,anchor_val,anchor_val,anchor_val,anchor_val]
    exact h i j
  exact True.intro

def graphTest (N : ℕ) := Test.both (equal (U (0 : Fin (N+1))) (scalar 1))
  (.both (each (N+1) fun i => unitBox (U i)) (comparisons N))

lemma graph_spec : Holds x (dim N) (graphTest N) ↔
    Samples (evalVec x (dim N) U : Vec (N+1)) (evalVec x (dim N) V) := by
  have e : (evalVec x (dim N) X : Vec (N+1)) =
      evalVec x (dim N) U - evalVec x (dim N) V := by
    ext i; exact val_minus _ _
  simp only [graphTest,Holds,equal_spec,val_scalar,Rat.cast_one,each_spec,unit_spec,
    comparisons_spec,e,Samples]
  rfl

def lookup {m : ℕ} (f : Fin m → Row) (i : ℕ) :=
  if h : i < m then f ⟨i,h⟩ else scalar 0

lemma lookup_val {m : ℕ} (n : ℕ) (f : Fin m → Row) (i : ℕ) :
    val x n (lookup f i) = pad (evalVec x n f) i := by
  unfold lookup pad
  split <;> simp [evalVec]

def fir {m : ℕ} (A : ℕ → ℚ) (f : Fin m → Row) (i : ℕ) : ℕ → Row
  | 0 => scalar 0
  | j+1 => plus (fir A f i j) (times (A j) (lookup f (i+j)))

def realSeq (A : ℕ → ℚ) : ℕ → ℝ := fun i => A i
lemma fir_val {m : ℕ} (n : ℕ) (A : ℕ → ℚ) (f : Fin m → Row) (i j : ℕ) :
    val x n (fir A f i j) = part (realSeq A) (pad (evalVec x n f)) i j := by
  unfold part
  induction j with
  | zero => simp [fir]
  | succ j ih => rw [fir,val_plus,ih,sum_range_succ,val_times,lookup_val]; rfl

def recurrence (A B : ℕ → ℚ) (r N : ℕ) := allRows (List.range (N+1)) fun i =>
  if i+r ≤ N then equal (fir A (U (N:=N)) i (r+1)) (fir B (V (N:=N)) i (r+1))
  else .yes

lemma rec_spec (A B : ℕ → ℚ) (r N : ℕ) :
    Holds x (dim N) (recurrence A B r N) ↔
    ∀ i, i+r ≤ N → part (realSeq A) (pad (evalVec x (dim N) (U (N:=N)))) i (r+1) =
      part (realSeq B) (pad (evalVec x (dim N) (V (N:=N)))) i (r+1) := by
  rw [recurrence,all_spec]
  constructor
  · intro h i l
    simpa only [ite_eq_left l,equal_spec,fir_val] using h i (List.mem_range.mpr (by omega))
  intro h i _
  split
  · rw [equal_spec,fir_val,fir_val];apply h;assumption
  exact True.intro

theorem encode (u v : Vec (N+1)) :
    ∃ x, evalVec x (dim N) U = u ∧ evalVec x (dim N) V = v := by
  let x := fun i : ℕ => if i < N+1 then pad u i else pad v (i-(N+1))
  refine ⟨x,?_,?_⟩
  · ext i
    rw [evalVec,U,val_var (by unfold dim;omega)]
    simp only [x,ite_eq_left i.isLt,padAt]
  ext i
  rw [evalVec,V,val_var (by unfold dim;omega)]
  simp only [x,ite_eq_right (show ¬ N+1+i.val < N+1 by omega),Nat.add_sub_cancel_left,padAt]

def window (A B : ℕ → ℚ) (r N : ℕ) :=
  possible (dim N) (.both (recurrence A B r N) (graphTest N))

theorem window_spec (A B : ℕ → ℚ) (r N : ℕ) :
    window A B r N = true ↔ RecWindow (realSeq A) (realSeq B) r N := by
  simp only [window,possible_spec,Holds,graph_spec,rec_spec]
  constructor
  · rintro ⟨x,e,s⟩
    exact ⟨_,_,s,e⟩
  rintro ⟨u,v,s,e⟩
  obtain ⟨x,h,g⟩ := encode u v
  exact ⟨x,by rw [h,g];exact ⟨e,s⟩⟩
end FiniteCOP
