import StabilityProofs.Proposition8
noncomputable section
namespace DiscreteIQC.IO.Gap
open OZF Periodic Recovery Finset Filter
open scoped Topology
set_option maxHeartbeats 1400000
variable {h : Sig} (hh : Summable fun j => ‖h j‖) {p : ℕ} [NeZero p] {c r : ℝ}

variable {k : ℝ} (h0 : h 0 = 0)
def block (n : ℕ) (s : Sig) : Vec n := fun i => s i.val
def output (h0 : h 0 = 0) (φ : ℝ → ℝ) (d : Sig) :=
  memory φ ((wellposed h h0 φ 1).solve d)

/-- Equation (2) with the unique solution from rest. The empty prefix is harmless. -/
def fromRest (h0 : h 0 = 0) (k : ℝ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∀ φ : ℝ → ℝ, Slope (fun s => φ s / k) → ∀ d : Sig, ∀ n : ℕ,
    Real.sqrt (sq (block n (output h0 φ d))) ≤ a * Real.sqrt (sq (block n d))}

lemma lengths {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (v w : Vec n) :
    Real.sqrt (sq v) ≤ a * Real.sqrt (sq w) ↔ sq v ≤ a^2 * sq w := by
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (sq0 w),and_iff_right (mul_nonneg ha (Real.sqrt_nonneg _))]

theorem fromRest_eq : fromRest h0 k = common h k := by
  ext a
  have e (φ : ℝ → ℝ) (n : ℕ) (s : Sig) :
      block n (DiscreteIQC.residual (conv h ∘ memory φ) 1 s) =
        block n s - sectionMap h n (φ ∘ block n s) := by
    funext i
    simp only [block,DiscreteIQC.residual,one_smul,Function.comp_apply,Pi.sub_apply,sections h n]
    rfl
  constructor
  · rintro ⟨ha,t⟩
    refine ⟨ha,?_⟩
    intro n φ sl s
    have z := t φ sl (DiscreteIQC.residual (conv h ∘ memory φ) 1 (pad s)) n
    have u : block n (pad s) = s := by ext i; simp [block,padAt]
    unfold output at z
    rw [lengths ha,(wellposed h h0 φ 1).left,e,u] at z
    have y : block n (memory φ (pad s)) = φ ∘ s := by ext i; simp [block,memory,padAt]
    rwa [y] at z
  · rintro ⟨ha,t⟩
    refine ⟨ha,?_⟩
    intro φ sl d n
    have z := t n φ sl (block n ((wellposed h h0 φ 1).solve d))
    rw [← e,(wellposed h h0 φ 1).right] at z
    rw [lengths ha]
    exact z

theorem least_from_rest (hk : 0 < k) (st : Physical h k) :
    IsLeast (fromRest h0 k) (gammaStar h k).toReal := by
  have m := optimum hk st
  rw [fromRest_eq,gammaStar,ite_eq_left ((exists_common hk).mp st),m.csInf_eq,ENNReal.toReal_ofReal m.1.1]
  exact m

theorem slope_iff (hk : 0 < k) (φ : ℝ → ℝ) :
    Slope (fun t => φ t / k) ↔ φ 0 = 0 ∧ ∀ u v : ℝ, u ≤ v →
      0 ≤ φ v - φ u ∧ φ v - φ u ≤ k * (v-u) := by
  have l (u v : ℝ) : v - φ v / k ≥ u - φ u / k ↔ φ v - φ u ≤ k * (v-u) := by
    rw [mul_comm k,← div_le_iff₀ hk,sub_div]
    constructor <;> intro e <;> linarith
  constructor
  · rintro ⟨z,m,r⟩
    exact ⟨(div_eq_zero_iff.mp z).resolve_right hk.ne',fun u v e =>
      ⟨sub_nonneg.mpr ((div_le_div_iff_of_pos_right hk).mp (m e)),(l u v).mp (r e)⟩⟩
  · rintro ⟨z,m⟩
    exact ⟨by simp [z],fun {u v} e => (div_le_div_iff_of_pos_right hk).mpr
      (sub_nonneg.mp (m u v e).1),fun {u v} e => (l u v).mpr (m u v e).2⟩
end DiscreteIQC.IO.Gap
