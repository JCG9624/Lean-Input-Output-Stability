import InputOutput.DiscreteTime.OZF
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

noncomputable section
namespace Multi
open DiscreteIQC.OZF Finset
variable {n : ℕ}

def Simplex (w : Vec n) := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def basis (i : Fin n) : Vec n := Pi.basisFun ℝ (Fin n) i

theorem basis_mem (i : Fin n) : Simplex (basis i) := by
  constructor
  · intro j
    simp [basis,Pi.single_apply]; split <;> norm_num
  simp [basis,Pi.single_apply]

def Primal (A : Vec n →ₗ[ℝ] Vec n) := ∃ w, Simplex w ∧ 0 ≤ A w
def Dual (A : Vec n →ₗ[ℝ] Vec n) := ∃ l, Simplex l ∧ ∀ j, ∑ i, l i * A (basis j) i < 0

theorem expand (w : Vec n) : ∑ i, w i • basis i = w := by
  simpa only [basis,Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin n)).sum_repr w

theorem incompatible {A : Vec n →ₗ[ℝ] Vec n} (hp : Primal A) (hd : Dual A) : False := by
  obtain ⟨w,⟨hw,s⟩,p⟩ := hp
  obtain ⟨l,⟨hl,_⟩,d⟩ := hd
  have pos : ∃ j, 0 < w j := by
    by_contra! e
    have z := sum_nonpos (s:=univ) fun i _ => e i
    linarith
  obtain ⟨j,hj⟩ := pos
  have t : ∑ k, w k * (∑ i, l i * A (basis k) i) < 0 :=
    sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (d i).le)
      ⟨j,mem_univ _,mul_neg_of_pos_of_neg hj (d j)⟩
  have q : 0 ≤ ∑ i, l i * A w i :=
    sum_nonneg fun i _ => mul_nonneg (hl i) (p i)
  have eq (i) : A w i = ∑ k, w k * A (basis k) i := by
    have eqn := congrFun (congrArg A (expand w)) i
    rw [map_sum,Finset.sum_apply] at eqn
    simpa only [map_smul,Pi.smul_apply,smul_eq_mul] using eqn.symm
  simp only [eq,mul_sum] at q
  simp only [mul_sum] at t
  rw [sum_comm] at t
  have u := sum_congr (s₁:=univ) rfl (fun i _ => sum_congr (s₁:=univ) rfl
    (fun k _ => mul_left_comm (l i) (w k) (A (basis k) i)))
  exact (not_lt_of_ge (q.trans u.le)) t

set_option linter.deprecated false in
theorem alternative [Nonempty (Fin n)] (A : Vec n →ₗ[ℝ] Vec n) :
    ¬ Primal A ↔ Dual A := by
  refine ⟨fun h => ?_,fun d p => incompatible p d⟩
  have dis : Disjoint (A '' stdSimplex ℝ (Fin n)) (Set.Ici 0) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨w,b,rfl⟩ a
    exact h ⟨w,b,a⟩
  obtain ⟨f,u,v,hf,hu,hv⟩ := geometric_hahn_banach_compact_closed
    ((convex_stdSimplex ℝ (Fin n)).linear_image A)
    ((isCompact_stdSimplex ℝ (Fin n)).image A.continuous_of_finiteDimensional)
    (convex_Ici _) isClosed_Ici dis
  have v0 := hv 0 (Set.mem_Ici.mpr le_rfl)
  rw [map_zero] at v0
  let l := fun i => f (basis i)
  have hl (i) : 0 ≤ l i := by
    by_contra! a
    let c := v / l i
    have hc : 0 ≤ c := div_nonneg_of_nonpos v0.le a.le
    have g := hv (c • basis i) (Set.mem_Ici.mpr (show 0 ≤ c • basis i from fun j => mul_nonneg hc ((basis_mem i).1 j)))
    rw [map_smul,smul_eq_mul] at g
    change v < v / l i * l i at g
    rw [div_mul_cancel₀ _ a.ne] at g
    exact lt_irrefl _ g
  have neg (j) : ∑ i, l i * A (basis j) i < 0 := by
    have t := (hf _ ⟨basis j,basis_mem j,rfl⟩).trans (hu.trans v0)
    rw [← expand (A (basis j)),map_sum] at t
    simpa only [map_smul,smul_eq_mul,l,mul_comm] using t
  have pos : 0 < ∑ i, l i := by
    by_contra! bad
    have z (i) : l i = 0 := le_antisymm ((single_le_sum (f:=l)
      (fun k _ => hl k) (mem_univ i)).trans bad) (hl i)
    simpa [z] using neg (Classical.arbitrary (Fin n))
  refine ⟨fun i => l i / (∑ j, l j),⟨fun i => div_nonneg (hl i) pos.le,?_⟩,fun j => ?_⟩
  · rw [← sum_div,div_self pos.ne']
  simp only [div_mul_eq_mul_div,← sum_div]
  exact div_neg_of_neg_of_pos (neg j) pos
end Multi
