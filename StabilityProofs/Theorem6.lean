import StabilityProofs.GridDual
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace DiscreteIQC.IO.Grid
open OZF Finset Periodic Recovery
open scoped Fin.NatCast ComplexConjugate Real InnerProductSpace
set_option maxHeartbeats 1200000
variable {p N : ℕ} [NeZero p] {h : Sig}

variable (hh : Summable fun j => ‖h j‖) {k : ℝ}

/-- Physical graph in the paper, alpha = 1/k. -/
def Graph (h : Sig) (hh : Summable fun j => ‖h j‖) (p : ℕ) [NeZero p] (k : ℝ) :=
  ∃ y : Vec p, y ≠ 0 ∧ K y (circ h hh p y - k⁻¹ • y)

omit [NeZero p] in
theorem scale_right (hk : 0 < k) (y x : Vec p) : K y (k • x) ↔ K y x := by
  have a (i : Fin (p+1)) : anchor (k • x) i = k * anchor x i := by
    cases i using Fin.cases <;> simp
  simp only [K,a,← mul_sub,mul_left_comm _ k,mul_nonneg_iff_of_pos_left hk]

omit [NeZero p] in
theorem positive_sq (y : Vec p) : 0 < sq y ↔ y ≠ 0 := by
  constructor
  · rintro e rfl
    simp [sq] at e
  · intro ne
    obtain ⟨i,l⟩ := Function.ne_iff.mp ne
    exact (sq_pos_of_ne_zero l).trans_le (single_le_sum (f:=fun i => (y i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ _))

theorem graph_iff (hk : 0 < k) :
    Orbit (k • h) (scaled h hh k) p ↔ Graph h hh p k := by
  have a (y : Vec p) : circ (k • h) (scaled h hh k) p y - y =
      k • (circ h hh p y - k⁻¹ • y) := by
    rw [scaled_circ,smul_sub,smul_inv_smul₀ hk.ne']
  constructor
  · rintro ⟨y,x,g,nz,e⟩
    refine ⟨y,(positive_sq y).mp nz,(scale_right hk _ _).mp ?_⟩
    rw [← a,← e,add_sub_cancel_left]
    exact g
  · rintro ⟨y,nz,g⟩
    refine ⟨y,_,(scale_right hk _ _).mpr g,(positive_sq y).mpr nz,?_⟩
    rw [← a,add_sub_cancel]

/-- All three statements of Theorem 6, plus certificates on the same
frequency grid at every length. No strict properness needed here. -/
theorem theorem6_full (hk : 0 < k) :
    (Supported (k • h) p p ↔ Graph h hh p k) ∧
    (Graph h hh p k ↔ Solution h hh p k) ∧
    (Solution h hh p k ↔ ∀ N, Supported (k • h) p N) := by
  exact ⟨(supported_iff (scaled h hh k)).trans (graph_iff hh hk),
    (graph_iff hh hk).symm.trans (orbit_solution hh hk),
    fun s => all_windows (scaled h hh k) ((orbit_solution hh hk).mpr s),
    fun c => (theorem6 hh hk).mp (c p)⟩

include hh in
theorem fails (hk : 0 < k) (h0 : h 0 = 0) (c : Supported (k • h) p p) :
    ¬ Physical h k := by
  have all := (theorem6_full hh hk).2.2.mp ((theorem6 hh hk).mp c)
  apply (not_congr (physical_iff h hk h0 hh)).mpr
  apply (Recovery.equivalence hk h0 hh).2.2.2.2.mpr
  intro n _
  obtain ⟨d,_⟩ := all n
  exact ⟨d⟩

/-- Include zero to make the set nonempty even before a small-gain estimate. -/
def kAS (h : Sig) := sSup (insert 0 {a : ℝ | 0 < a ∧ Physical h a})

include hh in
theorem upper (hk : 0 < k) (h0 : h 0 = 0) (c : Supported (k • h) p p) :
    kAS h ≤ k := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro l (rfl | ⟨hl,g⟩)
  · exact hk.le
  by_contra! u
  obtain ⟨φ,y,⟨z,s⟩,nz,e⟩ := (theorem6 hh hk).mp c
  refine fails hh hl h0 (p:=p) ?_ g
  apply (theorem6 hh hl).mpr
  refine ⟨φ,y,⟨z,fun a b t => ?_⟩,nz,e⟩
  exact ⟨(s a b t).1,(s a b t).2.trans (mul_le_mul_of_nonneg_right u.le (sub_nonneg.mpr t))⟩
end DiscreteIQC.IO.Grid
