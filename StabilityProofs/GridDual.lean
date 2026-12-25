import StabilityProofs.GridExtract
import StabilityProofs.GridMoments
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace DiscreteIQC.IO.Grid
open OZF Finset Periodic Recovery
open scoped Fin.NatCast ComplexConjugate Real InnerProductSpace
set_option maxHeartbeats 1200000
variable {p N : ℕ} [NeZero p] {h : Sig}

variable (hh : Summable fun k => ‖h k‖)

/-- Window length N can be smaller than, equal to, or larger than p. -/
theorem all_windows (o : Orbit h hh p) (N : ℕ) : Supported h p N := by
  obtain ⟨y,x,g,hpos,e⟩ := o
  let c := (Real.sqrt (sq y))⁻¹
  have cn : c^2 = (sq y)⁻¹ := by unfold c; rw [inv_pow,Real.sq_sqrt hpos.le]
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  let w := fun m => ‖ft y m‖^2 / ((p:ℝ)*sq y)
  have prob : ∑ m, w m = 1 := by
    unfold w
    rw [← sum_div,power,div_self (mul_pos hp hpos).ne']
  have graph (t : Fin p) : K (c • trail y N t) (c • trail x N t) := by
    exact graph_scale (z:=Sum.elim (trail y N t) (trail x N t)) (valid_trail g N t) c
  have moment (M : Block N) :
      ∑ t, full M (c • trail y N t) (c • trail x N t) =
      ∑ m, w m * density M (Recovery.wave h N (grid m)) := by
    simp only [scale_full,cn,← mul_sum,w,div_mul_eq_mul_div,← sum_div]
    rw [← stationary hh e M]
    field_simp
  let d : Dual h N :=
    ⟨p,(fun t => c • trail y N t),(fun t => c • trail x N t),graph,p,grid,w,
     fun m => div_nonneg (sq_nonneg _) (mul_pos hp hpos).le,prob,moment⟩
  exact pack d (fun j => ⟨j,rfl⟩)

theorem supported_iff : Supported h p p ↔ Orbit h hh p :=
  ⟨extract_orbit hh, fun o => all_windows hh o p⟩

variable {k : ℝ}
def Admissible (k : ℝ) (φ : ℝ → ℝ) : Prop := φ 0 = 0 ∧
  ∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ k*(b-a)

/-- The p samples are extended periodically. The signal y must be nonzero. -/
def Solution (h : Sig) (hh : Summable fun j => ‖h j‖) (p : ℕ) [NeZero p] (k : ℝ) :=
  ∃ (φ : ℝ → ℝ) (y : Vec p), Admissible k φ ∧ 0 < sq y ∧
    ∀ i, φ (circ h hh p y i) = y i

theorem scaled_circ (k : ℝ) (y : Vec p) :
    circ (k • h) (scaled h hh k) p y = k • circ h hh p y := by
  funext i
  simp [circ,mul_assoc,tsum_mul_left]

theorem orbit_solution (hk : 0 < k) :
    Orbit (k • h) (scaled h hh k) p ↔ Solution h hh p k := by
  constructor
  · rintro ⟨y,x,g,nz,e⟩
    have s := interp_slope g
    rw [scaled_circ hh] at e
    refine ⟨fun t => interp y x (k*t),y,⟨by simp [s.1],?_⟩,nz,?_⟩
    · intro a b l
      have v := mul_le_mul_of_nonneg_left l hk.le
      have u : k*a-interp y x (k*a) ≤ k*b-interp y x (k*b) := s.2.2 v
      exact ⟨sub_nonneg.mpr (s.2.1 v),by linarith⟩
    · intro i
      have t := interp_eq g i.succ
      simp only [anchor_succ] at t
      change interp y x ((k • circ h hh p y) i) = _
      rw [← e]
      exact t
  · rintro ⟨φ,y,⟨z,s⟩,nz,t⟩
    let ψ := fun u => φ (u/k)
    have a : Slope ψ := by
      refine ⟨by simp [ψ,z],?_,?_⟩
      · intro u v l
        exact sub_nonneg.mp (s _ _ (div_le_div_of_nonneg_right l hk.le)).1
      · intro u v l
        have d := (s _ _ (div_le_div_of_nonneg_right l hk.le)).2
        rw [← sub_div,mul_div_cancel₀ _ hk.ne'] at d
        unfold ψ
        linarith
    let r := circ (k • h) (scaled h hh k) p y
    have v : ψ ∘ r = y := by
      ext i
      simp [ψ,r,scaled_circ hh,mul_div_cancel_left₀ _ hk.ne',t]
    refine ⟨y,r-y,?_,nz,add_sub_cancel _ _⟩
    have b : K (ψ ∘ r) (r-ψ ∘ r) := OZF.graph a r
    rwa [v] at b

/-- Theorem 6: the matching-grid completely positive dual is exact. -/
theorem theorem6 (hk : 0 < k) :
    Supported (k • h) p p ↔ Solution h hh p k :=
  (supported_iff (scaled h hh k)).trans (orbit_solution hh hk)

end DiscreteIQC.IO.Grid
