import StabilityProofs.Gains
noncomputable section
namespace DiscreteIQC.IO.Gap
open OZF Periodic Recovery Finset Filter
open scoped Topology
set_option maxHeartbeats 1400000
variable {h : Sig} (hh : Summable fun j => ‖h j‖) {p : ℕ} [NeZero p] {c r : ℝ}

variable {k : ℝ}
def common (h : Sig) (k : ℝ) : Set ℝ := {a | 0 ≤ a ∧ ∀ n : ℕ, ∀ φ : ℝ → ℝ,
    Slope (fun s => φ s / k) → ∀ s : Vec n,
    sq (φ ∘ s) ≤ a^2 * sq (s - sectionMap h n (φ ∘ s))}

lemma rescale (hk : 0 < k) (a : ℝ) : k*a ∈ common h k ↔ a ∈ gains (k • h) := by
  constructor
  · rintro ⟨m,t⟩
    refine ⟨(mul_nonneg_iff_of_pos_left hk).mp m,?_⟩
    intro n ψ sl s
    have e : (fun x => (k • ψ) x / k) = ψ := by
      ext x; simp [mul_div_cancel_left₀ _ hk.ne']
    have z := t n (k • ψ) (by rwa [e]) s
    rw [show (k • ψ) ∘ s = k • (ψ ∘ s) from rfl,scale_sq,scale_section,mul_pow,mul_assoc] at z
    exact le_of_mul_le_mul_left z (sq_pos_of_pos hk)
  · rintro ⟨m,t⟩
    refine ⟨mul_nonneg hk.le m,?_⟩
    intro n φ sl s
    let ψ := fun x => φ x / k
    have e : φ ∘ s = k • (ψ ∘ s) := by
      ext i; exact (mul_div_cancel₀ _ hk.ne').symm
    rw [e,scale_sq,scale_section,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (t n ψ sl s) (sq_nonneg _)

def gammaStar (h : Sig) (k : ℝ) : ENNReal := by
  classical
  exact if (common h k).Nonempty then ENNReal.ofReal (sInf (common h k)) else ⊤
def reciprocal (h : Sig) (k : ℝ) := ((gammaStar h k)⁻¹).toReal

lemma exists_common (hk : 0 < k) : Physical h k ↔ (common h k).Nonempty := by
  rw [normalize h hk,stable]
  constructor
  · rintro ⟨a,m⟩; exact ⟨_,(rescale hk _).mpr m⟩
  · rintro ⟨a,m⟩
    exact ⟨a/k,(rescale hk _).mp (by rwa [mul_div_cancel₀ _ hk.ne'])⟩

lemma optimum (hk : 0 < k) (st : Physical h k) :
    IsLeast (common h k) (k*sInf (gains (k • h))) := by
  have m := least ((stable _).mp ((normalize h hk).mp st))
  refine ⟨(rescale hk _).mpr m.1,?_⟩
  intro a ha
  rw [mul_comm,← le_div_iff₀ hk]
  exact m.2 ((rescale hk _).mp (by rwa [mul_div_cancel₀ _ hk.ne']))

lemma reciprocal_eq (hk : 0 < k) : reciprocal h k = beta (k • h) / k := by
  classical
  unfold reciprocal gammaStar
  by_cases st : Physical h k
  · have m := optimum hk st
    rw [ite_eq_left ((exists_common hk).mp st),m.csInf_eq,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal m.1.1,mul_inv_rev,beta,div_eq_mul_inv]
  · have e := Set.not_nonempty_iff_eq_empty.mp (mt (stable _).mpr (mt (normalize h hk).mpr st))
    simp [mt (exists_common hk).mpr st,beta,e]
end DiscreteIQC.IO.Gap
