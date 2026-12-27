import SCComparison
noncomputable section
namespace Multi.SC
open Real DiscreteIQC DiscreteIQC.OZF DiscreteIQC.IO DiscreteIQC.IO.Periodic
open Explicit
open scoped ENNReal
variable {h : ℕ → ℝ} {k : ℝ}
set_option maxHeartbeats 800000

theorem dc_graph (hh : Summable fun j => ‖h j‖) (n : ℕ)
    (l : k⁻¹ ≤ ∑' j, h j) : Grid.Graph h hh (n+1) k := by
  have e := dc_circ (p:=n+1) hh
  unfold dc at e
  refine ⟨1,one_ne_zero,?_⟩
  rw [e,← sub_smul]
  intro i j
  have t (i : Fin (n+1+1)) : anchor (((∑' j, h j)-k⁻¹) • (1 : Vec (n+1))) i =
      ((∑' j, h j)-k⁻¹) * anchor (1 : Vec (n+1)) i := by
    cases i using Fin.cases <;> simp
  rw [t,t,← mul_sub,mul_left_comm]
  exact mul_nonneg (sub_nonneg.mpr l) (mul_self_nonneg _)

def nyquist (h : ℕ → ℝ) := (response h (Grid.grid (1 : Fin 2))).re

theorem nyquist_graph (hh : Summable fun j => ‖h j‖) (e : k⁻¹ = nyquist h) :
    Grid.Graph h hh 2 k := by
  let m : Fin 2 := 1
  refine ⟨wave m 0,?_,?_⟩
  · intro w
    have z := congrFun w (1 : Fin 2)
    have hx : index m 1 = 0 := by decide
    simp [wave,angle,hx] at z
  have r := response_formula hh m 0 k⁻¹
  have zero : residual (circ h hh 2) k⁻¹ (wave m 0) = 0 := by
    rw [r]
    ext i
    have eq : angle m i 0 = (index m i : ℝ)*π := by
      unfold angle step
      push_cast
      ring
    change k⁻¹ = (response h (Grid.grid m)).re at e
    simp [partner,e,eq,sin_int_mul_pi]
  change circ h hh 2 (wave m 0) - k⁻¹ • wave m 0 = 0 at zero
  rw [zero]
  have t (i : Fin (2+1)) : anchor (0 : Vec 2) i = 0 := by
    cases i using Fin.cases <;> simp
  intro i j
  simp only [t,sub_self,mul_zero,le_refl]

/-- A positive reciprocal slope from (25), or one of the two real endpoints. -/
def Single (h : ℕ → ℝ) (k : ℝ) : Prop :=
  k⁻¹ = (∑' j, h j) ∨ k⁻¹ = nyquist h ∨
    ∃ (n : ℕ) (m : Fin (n+1)), 3 ≤ n+1 ∧ 0 < m.val ∧ 2*m.val < n+1 ∧
      m.val.Coprime (n+1) ∧ k⁻¹ = score h m

theorem special_case (hh : Summable fun j => ‖h j‖) (hk : 0 < k) (w : Single h k) :
    ∃ n : ℕ, Grid.Solution h hh (n+1) k ∧ ∀ N, Grid.Supported (k • h) (n+1) N := by
  suffices ∃ n : ℕ, Grid.Supported (k • h) (n+1) (n+1) by
    obtain ⟨n,c⟩ := this
    have s := (Grid.theorem6 hh hk).mp c
    exact ⟨n,s,(Grid.theorem6_full hh hk).2.2.mp s⟩
  rcases w with e|e|⟨n,m,hp,_,_,hm,e⟩
  · exact ⟨0,(Grid.theorem6_full hh hk).1.mpr (dc_graph hh 0 e.le)⟩
  · exact ⟨1,(Grid.theorem6_full hh hk).1.mpr (nyquist_graph hh e)⟩
  refine ⟨n,?_⟩
  rcases lt_or_ge (∑' j, h j) k⁻¹ with l|l
  · simpa only [inv_inv] using (recover hh hp hm (inv_pos.mpr hk) e.le l).2.2.2
  exact (Grid.theorem6_full hh hk).1.mpr (dc_graph hh n l)

def margin (h : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ (k : ℝ) (_ : 0 < k) (_ : Physical h k), ENNReal.ofReal k
def cyc (h : ℕ → ℝ) (hh : Summable fun j => ‖h j‖) : ℝ≥0∞ :=
  ⨅ (k : ℝ) (_ : 0 < k) (n : ℕ) (_ : Grid.Solution h hh (n+1) k), ENNReal.ofReal k
def sc (h : ℕ → ℝ) : ℝ≥0∞ :=
  ⨅ (k : ℝ) (_ : 0 < k) (_ : Single h k), ENNReal.ofReal k

theorem comparison (hh : Summable fun j => ‖h j‖) (h0 : h 0 = 0) :
    margin h ≤ cyc h hh ∧ cyc h hh ≤ sc h := by
  constructor
  · refine iSup_le fun a => iSup_le fun ha => iSup_le fun g =>
      le_iInf fun k => le_iInf fun hk => le_iInf fun n => le_iInf fun s => ENNReal.ofReal_le_ofReal ?_
    by_contra! l
    refine Grid.fails hh ha h0 (p:=n+1) ?_ g
    apply (Grid.theorem6 hh ha).mpr
    obtain ⟨φ,y,⟨z,b⟩,nz,e⟩ := s
    exact ⟨φ,y,⟨z,fun x t r => ⟨(b x t r).1,(b x t r).2.trans
      (mul_le_mul_of_nonneg_right l.le (sub_nonneg.mpr r))⟩⟩,nz,e⟩
  refine le_iInf fun k => le_iInf fun hk => le_iInf fun w => ?_
  obtain ⟨n,s,_⟩ := special_case hh hk w
  unfold cyc
  exact iInf_le_of_le k (iInf_le_of_le hk (iInf_le_of_le n (iInf_le_of_le s le_rfl)))
end Multi.SC
