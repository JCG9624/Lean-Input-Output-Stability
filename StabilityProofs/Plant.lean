import StabilityProofs.UniformPeak
open Finset
noncomputable section
namespace Andrey
set_option maxHeartbeats 1200000

abbrev Sig := ℕ → ℝ
def lag (v : Sig) (t j : ℕ) : ℝ := if j ≤ t then v (t-j) else 0
@[simp] theorem lag_zero (v : Sig) (t) : lag v t 0 = v t := by simp [lag]
@[simp] theorem lag_start (v : Sig) (j) : lag v 0 (j+1) = 0 := by simp [lag]
@[simp] theorem lag_next (v : Sig) (t j) : lag v (t+1) (j+1) = lag v t j := by simp [lag]

def den (s : Sig) (t : ℕ) := 10*s t + 18*lag s t 1 + 9*lag s t 2
def num (y : Sig) (t : ℕ) := 11*lag y t 1 + 6*lag y t 2

/-- Zero prehistory. The transfer function from y to s-d is
(11 z + 6)/(10 z² + 18 z + 9). -/
def Plant (s y d : Sig) := ∀ t, den s t = num y t + den d t
def Loop (φ : ℝ → ℝ) (d s : Sig) := Plant s (φ ∘ s) d

theorem plant_iff {s y d : Sig} : Plant s y d ↔ ∀ t, den (s-d) t = num y t := by
  have e (j t) : lag (s-d) t j = lag s t j - lag d t j := by
    unfold lag; split <;> simp
  have p (t) : den (s-d) t = den s t - den d t := by
    unfold den; rw [e,e,Pi.sub_apply]; ring
  simp only [Plant,p,sub_eq_iff_eq_add]

def nextValue (φ : ℝ → ℝ) (d s : Sig) (t : ℕ) :=
  (num (φ ∘ s) t + den d t - 18*lag s t 1 - 9*lag s t 2)/10

theorem past (φ : ℝ → ℝ) (d s u : Sig) (t : ℕ) (he : ∀ i, i < t → s i = u i) :
    nextValue φ d s t = nextValue φ d u t := by
  have eq (f : ℝ → ℝ) (k : ℕ) (hk : 0 < k) :
      lag (f ∘ s) t k = lag (f ∘ u) t k := by
    unfold lag; split
    · simp only [Function.comp_apply,he (t-k) (by omega)]
    rfl
  have e (k : ℕ) (hk : 0 < k) : lag s t k = lag u t k := eq id k hk
  unfold nextValue num
  rw [eq φ 1 (by decide),eq φ 2 (by decide),e 1 (by decide),e 2 (by decide)]

def solve (φ : ℝ → ℝ) (d : Sig) : Sig :=
  Nat.lt_wfRel.wf.fix (fun t rec => nextValue φ d (fun i => if l : i < t then rec i l else 0) t)

theorem solve_eq (φ : ℝ → ℝ) (d : Sig) (t : ℕ) :
    solve φ d t = nextValue φ d (solve φ d) t := by
  unfold solve
  rw [WellFounded.fix_eq]
  apply past
  intro i hi
  simp [hi]

theorem loop_iff (φ : ℝ → ℝ) (d s : Sig) : Loop φ d s ↔ ∀ t, s t = nextValue φ d s t := by
  unfold Loop Plant nextValue
  apply forall_congr'
  intro t
  unfold den
  constructor <;> intro h <;> linarith

theorem unique (φ : ℝ → ℝ) (d s : Sig) : Loop φ d s ↔ s = solve φ d := by
  rw [loop_iff]
  constructor
  · intro hs
    funext t
    induction t using Nat.strong_induction_on with
    | ind t ih => exact (hs t).trans ((past φ d _ _ t ih).trans (solve_eq φ d t).symm)
  rintro rfl
  exact solve_eq φ d

def energy (s : Sig) (N : ℕ) := ∑ t ∈ range N, s t^2

def Stable (κ : ℝ) : Prop := ∃ g : ℝ, 0 < g ∧ ∀ φ, Slope κ φ → ∀ d N,
  energy (φ ∘ solve φ d) N ≤ g * energy d N

def block (v : Sig) (t : ℕ) : V := fun i => if i = 9 then 0 else lag v t (8-i.val)

theorem block_graph {κ : ℝ} {φ : ℝ → ℝ} (hf : Slope κ φ) (s : Sig) (t : ℕ) :
    Graph κ (block s t) (block (φ ∘ s) t) := by
  have e (i) : block (φ ∘ s) t i = φ (block s t i) := by
    unfold block lag; split
    · exact hf.1.symm
    split <;> simp [hf.1]
  refine ⟨by simp [block],by simp [block],?_⟩
  intro i j
  rw [e,e]
  exact hf.inc _ _

theorem lag_residual {s y d : Sig} (h : Plant s y d) (t j : ℕ) :
    10*lag s t j + 18*lag s t (j+1) + 9*lag s t (j+2) -
      (11*lag y t (j+1) + 6*lag y t (j+2)) = lag (den d) t j := by
  by_cases hj : j ≤ t
  · have e (v : Sig) (k : ℕ) : lag v t (j+k) = lag v (t-j) k := by
      unfold lag
      split_ifs <;> first | rfl | omega | rw [Nat.sub_sub]
    rw [e,e,e,e,show lag s t j = s (t-j) by simp [lag,hj],
        show lag (den d) t j = den d (t-j) by simp [lag,hj]]
    exact sub_eq_iff_eq_add'.mpr (h (t-j))
  simp [lag,hj,show ¬ j+1 ≤ t by omega,show ¬ j+2 ≤ t by omega]

theorem block_err {s y d : Sig} (h : Plant s y d) (t : ℕ) (i : Fin 7) :
    err (block s t) (block y t) i = lag (den d) t (6-i.val) := by
  fin_cases i <;> exact lag_residual h t _

end Andrey
