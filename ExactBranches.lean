import ExactElimination
namespace FiniteCOP
set_option maxHeartbeats 800000
inductive Test where
  | yes
  | row (r : Row)
  | both (p q : Test)
  | either (p q : Test)

def Holds (x : ℕ → ℝ) (n : ℕ) : Test → Prop
  | .yes => True
  | .row a => 0 ≤ val x n a
  | .both p q => Holds x n p ∧ Holds x n q
  | .either p q => Holds x n p ∨ Holds x n q

def branches : Test → List (List Row)
  | .yes => [[]]
  | .row a => [[a]]
  | .both p q => (branches p).flatMap fun a => (branches q).map fun b => a ++ b
  | .either p q => branches p ++ branches q

theorem branches_spec (x : ℕ → ℝ) (n : ℕ) (t : Test) :
    (∃ L ∈ branches t, Satisfies x n L) ↔ Holds x n t := by
  induction t with
  | yes => simp [branches,Holds,Satisfies]
  | row a => simp [branches,Holds,Satisfies]
  | either p q ih jh =>
    rw [branches,Holds,← ih,← jh]
    simp only [List.mem_append,or_and_right,exists_or]
  | both p q ih jh =>
    rw [branches,Holds,← ih,← jh]
    constructor
    · rintro ⟨l,hl,s⟩
      obtain ⟨a,ha,e⟩ := List.mem_flatMap.mp hl
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp e
      exact ⟨⟨a,ha,fun i h => s i (List.mem_append_left _ h)⟩,
        ⟨b,hb,fun i h => s i (List.mem_append_right _ h)⟩⟩
    rintro ⟨⟨a,ha,u⟩,⟨b,hb,v⟩⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,
      fun i hi => (List.mem_append.mp hi).elim (u i) (v i)⟩

def possible (n : ℕ) (t : Test) := (branches t).any (feasible n)
theorem possible_spec (n : ℕ) (t : Test) :
    possible n t = true ↔ ∃ x, Holds x n t := by
  simp only [possible,List.any_eq_true,feasible_spec,Feasible,← branches_spec]
  exact ⟨fun ⟨L,h,x,s⟩ => ⟨x,L,h,s⟩,fun ⟨x,L,h,s⟩ => ⟨L,h,x,s⟩⟩

variable {x : ℕ → ℝ} {n : ℕ}
def allRows {α : Type} (l : List α) (f : α → Test) : Test :=
  l.foldr (fun i t => Test.both (f i) t) Test.yes

theorem all_spec {α : Type} (l : List α) (f : α → Test) :
    Holds x n (allRows l f) ↔ ∀ i ∈ l, Holds x n (f i) := by
  induction l with
  | nil => simp [allRows,Holds]
  | cons i l ih =>
    change Holds x n (.both (f i) (allRows l f)) ↔ _
    simp [Holds,ih]

def each (m : ℕ) (f : Fin m → Test) := allRows (List.finRange m) f
@[simp] theorem each_spec (m : ℕ) (f : Fin m → Test) :
    Holds x n (each m f) ↔ ∀ i, Holds x n (f i) := by simp [each,all_spec]

def equal (a b : Row) := Test.both (.row (minus a b)) (.row (minus b a))
@[simp] theorem equal_spec (a b : Row) :
    Holds x n (equal a b) ↔ val x n a = val x n b := by
  simp only [equal,Holds,val_minus,sub_nonneg];exact and_comm.trans le_antisymm_iff.symm

def unitBox (a : Row) := Test.both (.row (minus (scalar 1) a)) (.row (plus (scalar 1) a))
@[simp] theorem unit_spec (a : Row) : Holds x n (unitBox a) ↔ |val x n a| ≤ 1 := by
  simp only [unitBox,Holds,val_minus,val_plus,val_scalar,Rat.cast_one,abs_le]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

def agree (a b : Row) := Test.either (.both (.row a) (.row b))
  (.both (.row (times (-1) a)) (.row (times (-1) b)))
@[simp] theorem agree_spec (a b : Row) :
    Holds x n (agree a b) ↔ 0 ≤ val x n a * val x n b := by
  simp [agree,Holds,mul_nonneg_iff]
end FiniteCOP
