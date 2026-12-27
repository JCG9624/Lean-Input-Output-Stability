import Paths
noncomputable section
namespace Dim
open Finset
variable {d : ℕ}
abbrev V (d : ℕ) := Fin d → ℝ
def edge (x y z : V d) := ∑ a, y a * (z a - x a)
def energy (s x : V d) := ∑ a, (s a - x a)^2
def Supports (F : V d → ℝ) (x y : V d) := ∀ z, F x + edge x y z ≤ F z
def Conv (F : V d → ℝ) := ∀ (x z : V d) (t : ℝ), 0 ≤ t → t ≤ 1 →
    F (x + t • (z-x)) ≤ F x + t*(F z-F x)
def Criteria {I : Type} [Fintype I] (X Y : I → V d) :=
  ∀ σ : Equiv.Perm I, cost (fun i j => edge (X i) (Y i) (X j)) σ ≤ 0
/-- Cyclic monotonicity written for all finite permutations, including cycles. -/
def Allowed (a : ℝ) (f : V d → V d) :=
  f 0 = 0 ∧ ∀ n (s : Fin n → V d), Criteria (fun i => s i - a • f (s i)) (f ∘ s)

theorem envelope {I : Type} [Fintype I] [Nonempty I] {X Y : I → V d}
    (c : Criteria X Y) : ∃ F : V d → ℝ, Continuous F ∧ Conv F ∧ ∀ i, Supports F (X i) (Y i) := by
  classical
  obtain ⟨b,h⟩ := potentials (w:=fun i j => edge (X i) (Y i) (X j))
    (fun i => by simp [edge]) c
  let A (i : I) (z : V d) := b i + edge (X i) (Y i) z
  let F (z : V d) := univ.sup' univ_nonempty (fun i => A i z)
  have l (i : I) (z) : A i z ≤ F z := le_sup' (fun j => A j z) (mem_univ i)
  refine ⟨F,?_,?_,?_⟩
  · have e : F = univ.sup' univ_nonempty A := by
      ext z; simp [F]
    rw [e]
    apply Continuous.finset_sup'
    intro i _
    unfold A edge
    fun_prop
  · intro x z t ht hu
    apply sup'_le
    intro i _
    have m : A i (x + t • (z-x)) = A i x + t*(A i z - A i x) := by
      unfold A edge
      rw [add_sub_add_left_eq_sub,← sum_sub_distrib,mul_sum,add_assoc,← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro j _
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
    rw [m]
    linarith [mul_le_mul_of_nonneg_left (l i x) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left (l i z) ht]
  intro i z
  have bnd : F (X i) ≤ b i := sup'_le _ _ (fun j _ => h j i)
  exact (add_le_add_left bnd _).trans (l i z)

variable {F : V d → ℝ} {a : ℝ}
def obj (F : V d → ℝ) (a : ℝ) (s x : V d) := 2*a*F x + energy s x

theorem minimize (ha : 0 < a) (hc : Continuous F) (hl : Supports F 0 0) (s : V d) :
    ∃ x, ∀ z, obj F a s x ≤ obj F a s z := by
  let R := energy s 0 + 1
  have en : 0 ≤ energy s 0 := sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ R := by unfold R;linarith
  let D := Set.Icc (fun i => s i-R) (fun i => s i+R)
  have small (z) (h : obj F a s z ≤ obj F a s 0) : z ∈ D := by
    have l := hl z
    simp [edge] at l
    unfold obj at h
    have ez : energy s z ≤ energy s 0 := by linarith [mul_le_mul_of_nonneg_left l ha.le]
    have b (i : Fin d) : (s i-z i)^2 ≤ energy s 0 :=
      (single_le_sum (f:=fun j => (s j-z j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans ez
    constructor <;> intro i <;> dsimp [R] <;> nlinarith [b i]
  have cont : Continuous (obj F a s) := by unfold obj energy;fun_prop
  obtain ⟨x,_,m⟩ := isCompact_Icc.exists_isMinOn
    (show D.Nonempty from ⟨0,small 0 le_rfl⟩) cont.continuousOn
  refine ⟨x,fun z => ?_⟩
  rcases le_total (obj F a s z) (obj F a s 0) with h|h
  · exact m (small z h)
  exact (m (small 0 le_rfl)).trans h
end Dim
