import DualHierarchy
import Theorem6Explicit

noncomputable section
namespace Multi.Explicit
open DiscreteIQC DiscreteIQC.OZF DiscreteIQC.IO DiscreteIQC.IO.Periodic
variable {n N : ℕ} {h : ℕ → ℝ} {k : ℝ}

/-- A window at least as long as the grid needs only the p-sample LP.
Here p = n+1 so that n counts the unanchored differences. -/
theorem hierarchy_iff_lp (hh : Summable fun j => ‖h j‖)
    (hk : 0 < k) (l : (∑' j, h j) < k⁻¹) (le : n+1 ≤ N) :
    Grid.Supported (k • h) (n+1) N ↔
      ∃ π : Order n, Primal (game (circ h hh (n+1)) k⁻¹ π) :=
  (Grid.finite_convergence (scaled h hh k) le).trans (grid_iff_lp hh hk l)

/-- The same scalar polygon works for the entire orbit. The construction
uses only differences of a single period, even when the dual is longer. -/
theorem hierarchy_construct (hh : Summable fun j => ‖h j‖) (h0 : h 0 = 0)
    (hk : 0 < k) (l : (∑' j, h j) < k⁻¹) (le : n+1 ≤ N)
    (d : Grid.Supported (k • h) (n+1) N) :
    ∃ (π : Order n) (w : Vec n), Simplex w ∧
      (∀ i, 0 ≤ game (circ h hh (n+1)) k⁻¹ π w i) ∧
      let C := circ h hh (n+1)
      let v := build π w
      let y := output C k⁻¹ (∑' j, h j) v
      let f := phi C k⁻¹ (∑' j, h j) v
      Allowed k f ∧ Vary y ∧ (∀ i, f (C y i) = y i) ∧ Unbounded h f ∧
        (∀ M, Grid.Supported (k • h) (n+1) M) ∧ ¬ Physical h k ∧ Grid.kAS h ≤ k := by
  obtain ⟨π,w,hw,hb⟩ := (hierarchy_iff_lp hh hk l le).mp d
  obtain ⟨hf,hv,he,hu,_,hn,hm⟩ := destabilising hh h0 hk l (π:=π) hw hb
  exact ⟨π,w,hw,hb,hf,hv,he,hu,(Grid.beyond_all (scaled h hh k) le).mp d,hn,hm⟩
end Multi.Explicit
