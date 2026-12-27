import RationalWindows
import EnergyBridge
import StabilityProofs.Proposition8

namespace FiniteCOP
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery Peak
set_option maxHeartbeats 1000000

/-- Coefficients in increasing powers of q. G=B/A, H=-G. -/
structure Data where
  A : List ℚ
  B : List ℚ
  k : ℚ
deriving Repr

def coeff (L : List ℚ) (i : ℕ) : ℚ := (L[i]?).getD 0
def Data.order (D : Data) := max D.A.length D.B.length - 1
def Data.left (D : Data) := coeff D.A
def Data.right (D : Data) (j : ℕ) := -coeff D.B j
def Data.scaled (D : Data) (j : ℕ) := D.k * D.right j

/-- A total Boolean check. N is the number of samples before the terminal one. -/
def certify (D : Data) (N : ℕ) : Bool := !window D.left D.scaled D.order N

/-- Semantic domain of the certification theorem. No stability of the
nonlinear feedback loop is assumed. -/
structure Model (D : Data) (h : Sig) : Prop where
  positive : 0 < D.k
  normalized : coeff D.A 0 = 1
  strict : coeff D.B 0 = 0
  summable : Summable fun j => ‖h j‖
  inverse : StableInverse (realSeq D.left)
  transfer : conv (realSeq D.left) h = realSeq D.right

variable {D : Data} {h : Sig}

lemma Model.hzero (M : Model D h) : h 0 = 0 := by
  have e := congrFun M.transfer 0
  simpa [conv_eval,realSeq,Data.left,Data.right,M.normalized,M.strict] using e

lemma end_left (D : Data) : Ends (realSeq D.left) (D.order+1) := by
  intro j l
  unfold Data.order at l
  simp [Data.left,realSeq,coeff,List.getElem?_eq_none (show D.A.length ≤ j by omega)]
lemma end_right (D : Data) : Ends (realSeq D.right) (D.order+1) := by
  intro j l
  unfold Data.order at l
  simp [Data.right,realSeq,coeff,List.getElem?_eq_none (show D.B.length ≤ j by omega)]

theorem certificate_spec (D : Data) (N : ℕ) : certify D N = true ↔
    ¬ RecWindow (realSeq D.left) ((D.k:ℝ) • realSeq D.right) D.order N := by
  have e : realSeq D.scaled = (D.k:ℝ) • realSeq D.right := by
    ext i; simp [realSeq,Data.scaled]
  rw [← e,← window_spec]
  simp [certify]

theorem persists {m n : ℕ} (le : m ≤ n) (e : certify D m = true) :
    certify D n = true :=
  (certificate_spec D n).mpr fun w => (certificate_spec D m).mp e (shorter le w)

theorem finite_gain (M : Model D h) :
    Physical h (D.k:ℝ) ↔ ∃ N, certify D N = true := by
  have k : 0 < (D.k:ℝ) := by exact_mod_cast M.positive
  rw [rational_iff k M.summable (end_left D) (end_right D) M.inverse M.transfer]
  exact exists_congr fun N => (certificate_spec D N).symm

def EnergyStable (h : Sig) (k : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, φ 0 = 0 →
    (∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ k*(b-a)) →
    ∀ d, FiniteEnergy (energy ℝ) d → FiniteEnergy (energy ℝ) (φ ∘ solve h φ 1 d)

/-- The certificate is sound and complete for input-output ℓ₂ stability. -/
theorem finite_energy (M : Model D h) :
    EnergyStable h D.k ↔ ∃ N, certify D N = true := by
  have k : 0 < (D.k:ℝ) := by exact_mod_cast M.positive
  exact (scalar_energy_iff_gain k M.hzero M.summable).trans (finite_gain M)

/-- Every sufficiently large stage succeeds in the stable case. -/
theorem eventually_accept (M : Model D h) :
    EnergyStable h D.k ↔ ∃ n, ∀ m ≥ n, certify D m = true := by
  rw [finite_energy M]
  exact ⟨fun ⟨n,e⟩ => ⟨n,fun _ l => persists l e⟩,fun ⟨n,e⟩ => ⟨n,e n le_rfl⟩⟩

/-- The exact strict gap of Corollary 5 can be recognised by a search
over recurrence windows. The two existential indices may differ. -/
theorem corollary5 (M : Model D h) :
    (∃ p : ℕ, ∃ _ : NeZero p,
      Gap.periodicResidual M.summable p D.k > Gap.boundary h p) ↔
    ∃ N, certify D N = true := by
  have k : 0 < (D.k:ℝ) := by exact_mod_cast M.positive
  exact (Gap.proposition8_stability M.summable k M.hzero).symm.trans (finite_gain M)

end FiniteCOP
