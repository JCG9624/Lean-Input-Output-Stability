import Synthesis
noncomputable section
namespace Dim
open Matrix Finset DiscreteIQC DiscreteIQC.IO
variable {p d : ℕ}

/-- E inserts the origin at label zero. -/
def E (p : ℕ) : Rect (p+1) p := of fun i j => if i=j.succ then 1 else 0

def P (σ : Equiv.Perm (Fin (p+1))) : Sq (p+1) :=
  of fun i j => if σ i = j then 1 else 0

theorem trace_B (T W : Sq p) (σ : Equiv.Perm (Fin (p+1))) :
    B T W σ = ( (E p)ᵀ * (1 - P σ) * E p * T * W ).trace := by
  have extn : E p * (T*W) * (E p)ᵀ = Matrix.of (border (T*W)) := by
    have nz (j : Fin p) : (0 : Fin (p+1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Matrix.mul_apply,E,border,nz,ite_mul,mul_ite]
  have prod (A : Sq (p+1)) (i) : (P σ * A) i i = A (σ i) i := by
    simp [P,Matrix.mul_apply,ite_mul]
  rw [Matrix.mul_assoc _ T W,Matrix.mul_assoc _ (E p),Matrix.mul_assoc (E p)ᵀ,
    Matrix.trace_mul_comm,Matrix.mul_assoc,extn,Matrix.sub_mul,Matrix.one_mul]
  simp only [Matrix.trace,diag_apply,Matrix.sub_apply,prod,of_apply,B]

def PaperTest (T : Sq p) (d : ℕ) :=
  ∃ W : Sq p, W.PosSemidef ∧ W.trace = 1 ∧ W.rank ≤ d ∧
    ∀ σ, 0 ≤ ((E p)ᵀ * (1 - P σ) * E p * T * W).trace

theorem paper_iff (T : Sq p) : Test T d ↔ PaperTest T d := by
  simp only [PaperTest,Test,Feasible,← trace_B]
  exact exists_congr fun W => by tauto

/-- Proposition 7, with a = 1/k and C the circular operator of H = -G. -/
theorem prescribed {C : Sq p} {k : ℝ} (hk : 0 < k) :
    Realises C k⁻¹ d ↔ PaperTest (L C k⁻¹) d :=
  (proposition7 (inv_pos.mpr hk)).trans (paper_iff _)

theorem least_positive {C : Sq p} {a : ℝ} (ha : 0 < a)
    (h : ∃ W, Feasible (L C a) W) :
    ∃ W, Feasible (L C a) W ∧ 0 < W.rank ∧ W.rank ≤ p ∧
      (∀ U, Feasible (L C a) U → W.rank ≤ U.rank) ∧
      ∀ d, Realises C a d ↔ W.rank ≤ d := by
  obtain ⟨W,b,m,r⟩ := minimum_dimension ha h
  refine ⟨W,b,?_,by simpa using rank_le_card_width W,m,r⟩
  by_contra! z
  obtain ⟨_,Y,_,n,_⟩ := (r 0).mpr z
  exact n (Matrix.ext fun _ j => Fin.elim0 j)

variable [NeZero p] {h : ℕ → ℝ} {k : ℝ}
/-- If the unranked problem fails, there is no finite signal dimension.
If it succeeds, one matrix attains the minimum over all dimensions. -/
theorem minimum_on_grid (hh : Summable fun j => ‖h j‖) (hk : 0 < k) :
    OZFdual h k⁻¹ p ↔
      ∃ W, Feasible (L (plant h hh p) k⁻¹) W ∧ 0 < W.rank ∧ W.rank ≤ p ∧
        (∀ U, Feasible (L (plant h hh p) k⁻¹) U → W.rank ≤ U.rank) ∧
        ∀ d, Realises (plant h hh p) k⁻¹ d ↔ W.rank ≤ d := by
  rw [← unrestricted hh]
  exact ⟨least_positive (inv_pos.mpr hk),fun ⟨W,b,_⟩ => ⟨W,b⟩⟩

theorem grid_endpoints (hh : Summable fun j => ‖h j‖) (hk : 0 < k) :
    (Realises (plant h hh p) k⁻¹ 1 ↔ Grid.Supported (k • h) p p) ∧
    ((∃ d, Realises (plant h hh p) k⁻¹ d) ↔ OZFdual h k⁻¹ p) ∧
    (Realises (plant h hh p) k⁻¹ p ↔ OZFdual h k⁻¹ p) := by
  have a := inv_pos.mpr hk
  have eq : Realises (plant h hh p) k⁻¹ p ↔ OZFdual h k⁻¹ p := by
    rw [proposition7 a,← unrestricted hh]
    exact ⟨fun ⟨W,b,_⟩ => ⟨W,b⟩,fun ⟨W,b⟩ => ⟨W,b,by simpa using rank_le_card_width W⟩⟩
  refine ⟨(proposition7 a).trans (scalar_grid hh hk),⟨?_,fun z => ⟨p,eq.mpr z⟩⟩,eq⟩
  rintro ⟨d,r⟩
  obtain ⟨W,b,_⟩ := (proposition7 a).mp r
  exact toOZF hh b
end Dim
