module
public import InputOutput.DiscreteTime.FIR
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Ring

/-! # Finite scalar OZF and full-block copositive tests
The original labels are never discarded. Label zero is the added origin.
A permutation lists labels in increasing order and its inverse gives ranks.
-/
@[expose] public noncomputable section
namespace DiscreteIQC.OZF
open Finset
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Order (n : ℕ) := Equiv.Perm (Fin (n+1))
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def anchor (x : Vec n) : Vec (n+1) := Fin.cons 0 x
@[simp] theorem anchor_zero (x : Vec n) : anchor x 0 = 0 := Fin.cons_zero _ _
@[simp] theorem anchor_succ (x : Vec n) (i : Fin n) : anchor x i.succ = x i :=
  Fin.cons_succ _ _ _

def K (x y : Vec n) : Prop :=
  ∀ i j, 0 ≤ (anchor x i - anchor x j) * (anchor y i - anchor y j)

def Slope (φ : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ Monotone φ ∧ Monotone (fun s => s - φ s)

theorem graph {φ : ℝ → ℝ} (h : Slope φ) (s : Vec n) :
    K (φ ∘ s) (fun i => s i - φ (s i)) := by
  have hx : anchor (φ ∘ s) = φ ∘ anchor s := by
    funext i; cases i using Fin.cases <;> simp [h.1]
  have hy : anchor (fun i => s i - φ (s i)) = fun i => anchor s i - φ (anchor s i) := by
    funext i; cases i using Fin.cases <;> simp [h.1]
  intro i j
  rw [hx,hy]
  rcases le_total (anchor s i) (anchor s j) with a|a
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.2.1 a)) (sub_nonpos.mpr (h.2.2 a))
  · exact mul_nonneg (sub_nonneg.mpr (h.2.1 a)) (sub_nonneg.mpr (h.2.2 a))

theorem common {x y : Vec n} (h : K x y) :
    ∃ σ : Order n, Monotone (anchor x ∘ σ) ∧ Monotone (anchor y ∘ σ) := by
  let s := anchor x + anchor y
  refine ⟨Tuple.sort s, ?_, ?_⟩ <;> intro i j hij <;>
    have a := Tuple.monotone_sort s hij <;>
    have b := h (Tuple.sort s i) (Tuple.sort s j) <;>
    simp only [Function.comp_apply,s,Pi.add_apply] at * <;>
    by_contra! hbad <;> nlinarith

def step (k : Fin n) (i : Fin (n+1)) : ℝ := if k.val < i.val then 1 else 0
def L (σ : Order n) : Mat n := Matrix.of fun i k =>
  step k (σ.symm i.succ) - step k (σ.symm 0)
def lift (σ : Order n) (a : Vec n) : Vec n := (L σ).mulVec a

def acc (a : Vec n) (i : Fin (n+1)) : ℝ := ∑ k, step k i * a k

theorem acc_step (a : Vec n) (i : Fin n) :
    acc a i.succ = acc a i.castSucc + a i := by
  have e (k : Fin n) : step k i.succ * a k =
      step k i.castSucc * a k + if k = i then a k else 0 := by
    by_cases h : k = i
    · subst k; simp [step]
    · have h' : k ≤ i ↔ k < i := by omega
      simp [step,h,h']
  simp [acc,e,sum_add_distrib]

def gaps (σ : Order n) (x : Vec n) : Vec n :=
  fun i => anchor x (σ i.succ) - anchor x (σ i.castSucc)

theorem reconstruct (σ : Order n) (x : Vec n) : lift σ (gaps σ x) = x := by
  have h (i : Fin (n+1)) : acc (gaps σ x) i = anchor x (σ i) - anchor x (σ 0) := by
    induction i using Fin.induction with
    | zero => simp [acc,step]
    | succ i ih => rw [acc_step,ih,gaps]; ring
  funext i
  change ∑ k, (step k (σ.symm i.succ) - step k (σ.symm 0)) * gaps σ x k = _
  simp only [sub_mul,sum_sub_distrib]
  change acc _ _ - acc _ _ = _
  rw [h,h]; simp

theorem ordered (σ : Order n) {a : Vec n} (ha : 0 ≤ a) :
    Monotone (anchor (lift σ a) ∘ σ) := by
  have e (i : Fin (n+1)) : anchor (lift σ a) i =
      acc a (σ.symm i) - acc a (σ.symm 0) := by
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [anchor_succ]
      change ∑ k, (step k (σ.symm i.succ) - step k (σ.symm 0)) * a k = _
      simp [sub_mul,sum_sub_distrib,acc]
  intro i j hij
  simp only [Function.comp_apply,e,Equiv.symm_apply_apply]
  apply sub_le_sub <;> try exact le_rfl
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (by unfold step; split_ifs <;> first | norm_num1; done | omega) (ha k)

def Valid (q : Vec n → Vec n → ℝ) := ∀ x y, K x y → 0 ≤ q x y
def COP (q : Vec n → Vec n → ℝ) :=
  ∀ σ : Order n, ∀ a b : Vec n, 0 ≤ a → 0 ≤ b → 0 ≤ q (lift σ a) (lift σ b)

theorem valid_iff_cop (q : Vec n → Vec n → ℝ) : Valid q ↔ COP q := by
  constructor
  · intro h σ a b ha hb
    apply h
    intro i j
    have e {c : Vec n} (hc : 0 ≤ c) {r s : Fin (n+1)} (hrs : σ.symm r ≤ σ.symm s) :
        anchor (lift σ c) r ≤ anchor (lift σ c) s := by
      simpa using ordered σ hc hrs
    rcases le_total (σ.symm i) (σ.symm j) with t|t
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (e ha t)) (sub_nonpos.mpr (e hb t))
    · exact mul_nonneg (sub_nonneg.mpr (e ha t)) (sub_nonneg.mpr (e hb t))
  · intro h x y hk
    obtain ⟨σ,hx,hy⟩ := common hk
    simpa only [reconstruct] using h σ (gaps σ x) (gaps σ y)
      (fun i => sub_nonneg.mpr (hx Fin.castSucc_lt_succ.le))
      (fun i => sub_nonneg.mpr (hy Fin.castSucc_lt_succ.le))

def DHD (M : Mat n) : Prop :=
  (∀ i j, i ≠ j → M i j ≤ 0) ∧ (∀ i, 0 ≤ ∑ j, M i j) ∧ (∀ j, 0 ≤ ∑ i, M i j)

def cross (M : Mat n) (x y : Vec n) := ∑ i, ∑ j, y i * x j * M i j

theorem cross_eq (M : Mat n) (x y : Vec n) :
    cross M x y = dotProduct y (M.mulVec x) := by
  simp only [cross,dotProduct,Matrix.mulVec,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem row_test {M : Mat n} (hm : DHD M) (x y : Vec n)
    (diag : ∀ i, 0 ≤ y i * x i) (sub : ∀ i j, y i * x j ≤ y i * x i) :
    0 ≤ cross M x y := by
  apply sum_nonneg
  intro i _
  have h := mul_nonneg (diag i) (hm.2.1 i)
  rw [mul_sum] at h
  refine h.trans (sum_le_sum fun j _ => ?_)
  by_cases e : i = j
  · subst j; exact le_rfl
  · exact mul_le_mul_of_nonpos_right (sub i j) (hm.1 i j e)

theorem cross_swap (M : Mat n) (x y : Vec n) :
    cross M x y = cross M.transpose y x := by
  unfold cross
  rw [sum_comm]
  simp only [Matrix.transpose_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem DHD.tr {M : Mat n} (hm : DHD M) : DHD M.transpose :=
  ⟨fun i j h => hm.1 j i h.symm, hm.2.2, hm.2.1⟩

def col (σ : Order n) (k : Fin n) : Vec n := fun i => L σ i k

theorem col_diag (σ : Order n) (k r i : Fin n) : 0 ≤ col σ k i * col σ r i := by
  simp only [col,L,Matrix.of_apply,step]
  split_ifs <;> first | omega | norm_num

theorem entry_le {M : Mat n} (hm : DHD M) (σ : Order n) {k r : Fin n} (h : k ≤ r) :
    0 ≤ cross M (col σ r) (col σ k) := by
  have hh : k.val ≤ r.val := h
  by_cases a : k.val < (σ.symm 0).val
  · apply row_test hm _ _ (col_diag σ k r)
    intro i j
    simp only [col,L,Matrix.of_apply,step,a, ↓reduceIte]
    split_ifs <;> first | omega | norm_num
  · rw [cross_swap]
    apply row_test hm.tr _ _ (col_diag σ r k)
    intro i j
    simp only [col,L,Matrix.of_apply,step,a, ↓reduceIte]
    split_ifs <;> first | omega | norm_num

theorem entry {M : Mat n} (hm : DHD M) (σ : Order n) (k r : Fin n) :
    0 ≤ cross M (col σ r) (col σ k) := by
  rcases le_total k r with h|h
  · exact entry_le hm σ h
  · rw [cross_swap]; exact entry_le hm.tr σ h

theorem expand_left (M : Mat n) (σ : Order n) (a y : Vec n) :
    cross M (lift σ a) y = ∑ r, a r * cross M (col σ r) y := by
  simp only [cross,lift,Matrix.mulVec,dotProduct,mul_sum,sum_mul]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro j _
  unfold col
  ring

theorem sufficient {M : Mat n} (hm : DHD M) : Valid (cross M) := by
  rw [valid_iff_cop]
  intro σ a b ha hb
  rw [expand_left]
  apply sum_nonneg
  intro r _
  apply mul_nonneg (ha r)
  rw [cross_swap,expand_left]
  exact sum_nonneg fun k _ => mul_nonneg (hb k) (entry hm.tr σ _ _)

def basis (i : Fin n) : Vec n := fun j => if j = i then 1 else 0

theorem one_test (i : Fin n) : K 1 (basis i) := by
  intro r s
  cases r using Fin.cases <;> cases s using Fin.cases <;>
    simp [basis] <;> split <;> norm_num

theorem K.swap {x y : Vec n} (h : K x y) : K y x := by
  intro i j
  rw [mul_comm]
  exact h i j

theorem off_test {i j : Fin n} (h : i ≠ j) : K (basis j) (-basis i) := by
  intro r s
  cases r using Fin.cases <;> cases s using Fin.cases <;>
    simp [basis] <;> split_ifs <;> first | (norm_num; done) | grind

theorem necessary {M : Mat n} (h : Valid (cross M)) : DHD M := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    have e := h _ _ (off_test hij)
    simpa [cross,basis,ite_mul,mul_ite] using e
  · intro i
    simpa [cross,basis,ite_mul] using h _ _ (one_test i)
  · intro j
    simpa [cross,basis,ite_mul] using h _ _ (one_test j).swap

theorem ozf_iff (M : Mat n) : Valid (cross M) ↔ DHD M := ⟨necessary,sufficient⟩

/-- A common scalar interpolant. Every supporting ramp has slopes in [0,1]. -/
def interp (x y : Vec n) (s : ℝ) :=
  univ.sup' univ_nonempty (fun i => min (anchor x i) (s - anchor y i))

theorem interp_eq {x y : Vec n} (h : K x y) (i : Fin (n+1)) :
    interp x y (anchor x i + anchor y i) = anchor x i := by
  unfold interp
  apply le_antisymm
  · apply sup'_le
    intro j _
    apply min_le_iff.mpr
    by_cases e : anchor x j ≤ anchor x i
    · exact Or.inl e
    · right
      have hy : anchor y i ≤ anchor y j := by
        by_contra! hbad
        exact (not_lt_of_ge (h j i)) (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_not_ge e))
          (sub_neg.mpr hbad))
      linarith
  · exact le_sup'_of_le _ (mem_univ i) (by simp)

theorem interp_slope {x y : Vec n} (h : K x y) : Slope (interp x y) := by
  refine ⟨by simpa using interp_eq h 0, ?_, ?_⟩
  · intro a b hab
    unfold interp
    apply sup'_le
    intro i hi
    apply le_sup'_of_le _ hi
    exact min_le_min le_rfl (by linarith)
  · intro a b hab
    change a - interp x y a ≤ b - interp x y b
    suffices he : interp x y b ≤ interp x y a + (b-a) by linarith
    unfold interp
    apply sup'_le
    intro i hi
    have hi' := le_sup' (s := univ) (fun j => min (anchor x j) (a - anchor y j)) hi
    have h₁ := min_le_left (anchor x i) (b - anchor y i)
    have h₂ := min_le_right (anchor x i) (b - anchor y i)
    rcases le_total (anchor x i) (a - anchor y i) with ht|ht
    · rw [min_eq_left ht] at hi'; linarith
    · rw [min_eq_right ht] at hi'; linarith

theorem valid_iff_graph (q : Vec n → Vec n → ℝ) : Valid q ↔
    ∀ φ : ℝ → ℝ, Slope φ → ∀ s : Vec n, 0 ≤ q (φ ∘ s) (fun i => s i - φ (s i)) := by
  refine ⟨fun h _ hφ s => h _ _ (graph hφ s), ?_⟩
  intro h x y hk
  have he (i : Fin n) : interp x y (x i + y i) = x i := by simpa using interp_eq hk i.succ
  have hx : interp x y ∘ (x+y) = x := funext he
  simpa only [hx,Pi.add_apply,he,add_sub_cancel_left] using h _ (interp_slope hk) (x+y)

abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
abbrev Block (n : ℕ) := Matrix (Idx n) (Idx n) ℝ

def quad (P : Block n) (z : Idx n → ℝ) := dotProduct z (P.mulVec z)
def full (P : Block n) (x y : Vec n) := quad P (Sum.elim x y)
def transfer (σ : Order n) : Block n := Matrix.fromBlocks (L σ) 0 0 (L σ)
def Copositive (P : Block n) := ∀ z : Idx n → ℝ, 0 ≤ z → 0 ≤ quad P z
def Certificate (P : Block n) :=
  ∀ σ : Order n, Copositive ((transfer σ).transpose * P * transfer σ)

theorem congruence (P : Block n) (σ : Order n) (z : Idx n → ℝ) :
    quad ((transfer σ).transpose * P * transfer σ) z =
    full P (lift σ (z ∘ Sum.inl)) (lift σ (z ∘ Sum.inr)) := by
  have he : (transfer σ).mulVec z =
      Sum.elim (lift σ (z ∘ Sum.inl)) (lift σ (z ∘ Sum.inr)) := by
    rw [transfer,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,add_zero,zero_add]
    funext i; cases i <;> rfl
  unfold full quad
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose,he]

theorem full_iff (P : Block n) : Valid (full P) ↔ Certificate P := by
  rw [valid_iff_cop]
  constructor
  · intro h σ z hz
    rw [congruence]
    exact h σ _ _ (fun i => hz (.inl i)) (fun i => hz (.inr i))
  · intro h σ a b ha hb
    have hz : (0 : Idx n → ℝ) ≤ Sum.elim a b := by
      intro i
      cases i with
      | inl i => exact ha i
      | inr i => exact hb i
    exact (congruence P σ _ ▸ h σ _ hz : 0 ≤ full P (lift σ (Sum.elim a b ∘ Sum.inl))
      (lift σ (Sum.elim a b ∘ Sum.inr)))

/-- The factor 1/2 makes the symmetric block evaluate to exactly yᵀ M x. -/
def ozfBlock (M : Mat n) : Block n :=
  (1/2:ℝ) • Matrix.fromBlocks 0 M.transpose M 0

theorem full_ozf (M : Mat n) : full (ozfBlock M) = cross M := by
  funext x y
  rw [full,quad,ozfBlock,Matrix.smul_mulVec,dotProduct_smul,
    Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,zero_add,add_zero]
  have h : dotProduct (Sum.elim x y)
      (Matrix.fromBlocks 0 M.transpose M 0 |>.mulVec (Sum.elim x y)) =
      dotProduct x (M.transpose.mulVec y) + dotProduct y (M.mulVec x) := by
    rw [Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,zero_add,add_zero]
    unfold dotProduct
    rw [Fintype.sum_sum_type]
    rfl
  rw [Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,zero_add,add_zero] at h
  rw [h,← cross_eq,← cross_eq,← cross_swap M x y,smul_eq_mul]
  ring

theorem ozf_cop_iff (M : Mat n) : Certificate (ozfBlock M) ↔ DHD M := by
  rw [← full_iff,full_ozf,ozf_iff]

end DiscreteIQC.OZF
