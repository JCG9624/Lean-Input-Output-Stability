module
public import InputOutput.DiscreteTime.IOConverse
import Mathlib.Tactic.Ring

/-! Energy bounds on zero-extended blocks. -/
@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology
abbrev Sig := Signal ℝ
abbrev E := en (energy ℝ)
abbrev Bound := BoundedBy (energy ℝ)
def Ends (a : Sig) (n : ℕ) := ∀ i, n ≤ i → a i = 0
def res (h y x : Sig) : Sig := y + x - conv h y
def Compat (a b c d : ℝ) := 0 ≤ (a-c)*(b-d)
def Ordered (y x : Sig) := ∀ i j, Compat (y i) (x i) (y j) (x j)
def Strict (y x : Sig) := ∀ i, (y i = 0 ∧ x i = 0) ∨ 0 < y i * x i

variable {h y x z : Sig} {m n : ℕ}

theorem esq (v : Sig) (n : ℕ) : E v n = ∑ i ∈ range n, v i ^ 2 := by
  simp [E,en_eq_sum,Real.norm_eq_abs]

theorem enn (v : Sig) (n : ℕ) : 0 ≤ E v n := en_nonneg v n

theorem econgr {u v : Sig} (a : ∀ i, i < n → u i = v i) : E u n = E v n := by
  rw [esq,esq]
  exact sum_congr rfl fun i hi => by rw [a i (mem_range.mp hi)]

theorem eend (a : Ends y n) : Bound y (E y n) := by
  have e : cut n y = y := by
    ext i; unfold cut; split <;> simp_all [Ends]
  simpa only [e] using cut_bound (energy ℝ) y n

theorem esmul (c : ℝ) (y : Sig) (n : ℕ) : E (c • y) n = c^2 * E y n := by
  simp [esq,mul_pow,mul_sum]

theorem eadd (u v : Sig) (n : ℕ) : E (u+v) n ≤ 2*E u n + 2*E v n := by
  simp only [esq,Pi.add_apply,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i-v i)]

theorem epart {u v : Sig} (hm : m ≤ n) (eq : ∀ i, m ≤ i → i < n → u i = v i) :
    E u n - E u m = E v n - E v m := by
  rw [esq,esq,esq,esq,← sum_Ico_eq_sub _ hm,← sum_Ico_eq_sub _ hm]
  exact sum_congr rfl fun i hi => by rw [eq i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]

theorem bound_res (hh : Summable fun i => ‖h i‖) (hy : Ends y n) (hx : Ends x n) :
    ∃ B : ℝ, 0 ≤ B ∧ Bound (res h y x) B := by
  obtain ⟨b,hb⟩ := (conv_gain h hh).maps_finite ⟨_,eend hy⟩
  have hu : Ends (y+x) n := fun i hi => by simp [hy i hi,hx i hi]
  refine ⟨2*E (y+x) n + 2*b,?_,?_⟩
  · linarith [enn (y+x) n,enn (conv h y) 0,hb 0]
  intro T
  unfold res
  rw [sub_eq_add_neg]
  apply (eadd _ _ _).trans
  rw [show E (-conv h y) T = E (conv h y) T by simp [esq]]
  linarith [eend hu T,hb T]

/-- A zero-extended block of unit-relative small full disturbance. -/
def Packets (h : Sig) := ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (y x : Sig),
  Ends y n ∧ Ends x n ∧ Ordered y x ∧ 0 < E y n ∧ Bound (res h y x) (ε * E y n)

theorem tight (hh : Summable fun i => ‖h i‖) (hp : Packets h) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (y x : Sig), Ends y n ∧ Ends x n ∧ Ordered y x ∧ Strict y x ∧
    0 < E y n ∧ Bound (res h y x) (ε * E y n) := by
  obtain ⟨n,y,x,hy,hx,ho,hp',hb⟩ := hp (ε/4) (by positivity)
  obtain ⟨B,hB,hc⟩ := bound_res hh hx hy
  let c := Real.sqrt (ε * E y n / (4*(B+1)))
  have hcp : 0 < c := Real.sqrt_pos_of_pos (by positivity)
  have hc2 : c^2 * (4*(B+1)) = ε * E y n := by
    unfold c
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have sign (i : ℕ) : 0 ≤ y i * x i := by
    simpa [Compat,hy n le_rfl,hx n le_rfl] using ho i n
  have grow : E y n ≤ E (y+c • x) n := by
    rw [esq,esq]
    apply sum_le_sum
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    nlinarith [mul_nonneg hcp.le (sign i),sq_nonneg (c*x i)]
  refine ⟨n,y+c • x,x+c • y,fun i hi => by simp [hy i hi,hx i hi],
    fun i hi => by simp [hy i hi,hx i hi],?_,?_,hp'.trans_le grow,?_⟩
  · intro i j
    have hz := ho i j
    unfold Compat at hz ⊢
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    nlinarith only [hz,mul_nonneg (sq_nonneg c) hz,
      mul_nonneg hcp.le (sq_nonneg (y i-y j)),mul_nonneg hcp.le (sq_nonneg (x i-x j))]
  · intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have h1 := mul_nonneg hcp.le (sq_nonneg (y i))
    have h2 := mul_nonneg hcp.le (sq_nonneg (x i))
    have h3 := mul_nonneg (sq_nonneg c) (sign i)
    by_cases a : y i = 0
    · by_cases b : x i = 0
      · simp [a,b]
      right
      nlinarith only [h1,h3,sign i,mul_pos hcp (sq_pos_of_ne_zero b)]
    right
    nlinarith only [h2,h3,sign i,mul_pos hcp (sq_pos_of_ne_zero a)]
  · intro T
    rw [show res h (y+c • x) (x+c • y) = res h y x + c • res h x y by
      unfold res; rw [map_add,map_smul,smul_sub,smul_add]; abel]
    apply (eadd _ _ _).trans
    rw [esmul]
    linarith only [hc2,sq_nonneg c,hb T,mul_le_mul_of_nonneg_left (hc T) (sq_nonneg c),
      mul_le_mul_of_nonneg_left grow he.le]
end DiscreteIQC.IO.Recovery
