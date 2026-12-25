import StabilityProofs.Alternative
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Multi
open DiscreteIQC.OZF Finset
set_option maxHeartbeats 1000000
variable {n : ℕ}

def Allowed (k : ℝ) (f : ℝ → ℝ) :=
  f 0 = 0 ∧ ∀ a b : ℝ, a ≤ b → f a ≤ f b ∧ f b - f a ≤ k * (b-a)

def Vary {ι : Type} (v : ι → ℝ) := ∃ i j, v i ≠ v j
def Orbit (C : Vec n →ₗ[ℝ] Vec n) (k : ℝ) :=
  ∃ (φ : ℝ → ℝ) (y : Vec n), Allowed k φ ∧ Vary y ∧ ∀ i, φ (C y i) = y i

def dc (C : Vec n →ₗ[ℝ] Vec n) (g : ℝ) := C 1 = g • (1 : Vec n)
def residual (C : Vec n →ₗ[ℝ] Vec n) (a : ℝ) := C - a • LinearMap.id (R:=ℝ) (M:=Vec n)
theorem res (C : Vec n →ₗ[ℝ] Vec n) (a : ℝ) (v : Vec n) (i) :
    residual C a v i = C v i - a * v i := rfl

theorem realize {s y : Vec n} {a : ℝ} (ha : 0 < a)
    (g : K (a • y) (s - a • y)) : ∃ f, Allowed a⁻¹ f ∧ ∀ i, f (s i) = y i := by
  let F := interp (a • y) (s-a • y)
  have hf : Slope F := interp_slope g
  refine ⟨fun t => F t / a,⟨by simp [hf.1],?_⟩,?_⟩
  · intro u v h
    have e : u - F u ≤ v - F v := hf.2.2 h
    refine ⟨div_le_div_of_nonneg_right (hf.2.1 h) ha.le,?_⟩
    rw [← sub_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) ha.le
  intro i
  have e := interp_eq g i.succ
  simp only [anchor_succ,Pi.sub_apply,add_sub_cancel] at e
  change F (s i) = a * y i at e
  dsimp only
  rw [e,mul_div_cancel_left₀ _ ha.ne']

/-- An interval intersection formula for the anchoring shift.
No assumption on the column sums is needed. -/
theorem shift [Nonempty (Fin n)] {C : Vec n →ₗ[ℝ] Vec n} {g a : ℝ}
    (hg : dc C g) (ha : 0 < a) (l : g < a)
    (v : Vec n) (hv : Vary v)
    (o : ∀ i j, v i ≤ v j ∧ residual C a v i ≤ residual C a v j ∨
      v j ≤ v i ∧ residual C a v j ≤ residual C a v i) : Orbit C a⁻¹ := by
  let x := residual C a v
  let z := fun i => -x i / (a-g)
  let c := univ.sup' univ_nonempty (fun i => min (v i) (z i))
  have h (i) : min (v i) (z i) ≤ c := le_sup' (fun j => min (v j) (z j)) (mem_univ i)
  have u (i) : c ≤ max (v i) (z i) := by
    apply sup'_le
    intro j _
    rcases o j i with b|b
    · exact (min_le_left _ _).trans (b.1.trans (le_max_left _ _))
    have m : x i ≤ x j := b.2
    exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right (neg_le_neg m)
      (sub_nonneg.mpr l.le)).trans (le_max_right _ _))
  let y := v-c • (1:Vec n)
  have ey (i) : y i = v i-c := by simp [y]
  have ex (i) : (C y - a • y) i = x i + (a-g)*c := by
    unfold dc at hg
    simp only [y,map_sub,map_smul,hg,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Pi.one_apply,x,res]; ring
  have d (i) : 0 ≤ (a • y) i * (C y - a • y) i := by
    rw [Pi.smul_apply,smul_eq_mul,ey,ex]
    have hz : z i * (a-g) = -x i := div_mul_cancel₀ _ (sub_pos.mpr l).ne'
    rcases le_total (v i) (z i) with e|e
    · have f := h i; have q := u i
      rw [min_eq_left e] at f; rw [max_eq_right e] at q
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le
        (sub_nonpos.mpr f)) (by nlinarith [mul_le_mul_of_nonneg_right q (sub_nonneg.mpr l.le)])
    have f := h i; have q := u i
    rw [min_eq_right e] at f; rw [max_eq_left e] at q
    exact mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr q))
      (by nlinarith [mul_le_mul_of_nonneg_right f (sub_nonneg.mpr l.le)])
  have b : K (a • y) (C y - a • y) := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · simp only [anchor_zero,anchor_succ,zero_sub,neg_mul_neg]; apply d
    · simp only [anchor_zero,anchor_succ,sub_zero];apply d
    rename_i i j
    simp only [anchor_succ,Pi.smul_apply,smul_eq_mul,ey,ex]
    rcases (show v i ≤ v j ∧ x i ≤ x j ∨ v j ≤ v i ∧ x j ≤ x i from o i j) with e|e
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (by linarith [e.1]) ha.le)) (by linarith [e.2])
    exact mul_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (by linarith [e.1]) ha.le)) (by linarith [e.2])
  obtain ⟨φ,hφ,p⟩ := realize ha b
  obtain ⟨i,j,t⟩ := hv
  exact ⟨φ,y,hφ,⟨i,j,by rw [ey,ey];exact fun e => t (by linarith)⟩,p⟩
end Multi
