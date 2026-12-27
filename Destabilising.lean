import Construction
import StabilityProofs.Theorem6

/-! Match the paper's explicit function to the physical (unscaled) loop. -/
noncomputable section
namespace Multi.Explicit
open DiscreteIQC DiscreteIQC.OZF DiscreteIQC.IO DiscreteIQC.IO.Periodic
open Finset Filter
open scoped Fin.NatCast
variable {h : ℕ → ℝ} {p n : ℕ} {k : ℝ}

/-- Every proposed squared gain fails on a finite prefix for this fixed function.
The input from rest is s minus the lower-triangular plant section applied to y. -/
def Unbounded (h : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∀ B : ℝ, 0 < B → ∃ N : ℕ, ∃ s : Vec N,
    B * DiscreteIQC.IO.sq (s - sectionMap h N (f ∘ s)) < DiscreteIQC.IO.sq (f ∘ s)

/-- Fixed-function version of the shift averaging argument in Periodic.lean. -/
theorem prefix_to_circle [NeZero p] (hh : Summable fun j => ‖h j‖)
    {φ : ℝ → ℝ} {g : ℝ} (hg : 0 < g)
    (hp : ∀ n, ∀ s : Vec n, DiscreteIQC.IO.sq (φ ∘ s) ≤ g * DiscreteIQC.IO.sq (s - sectionMap h n (φ ∘ s)))
    (s : Vec p) : DiscreteIQC.IO.sq (φ ∘ s) ≤ g * DiscreteIQC.IO.sq (s - circ h hh p (φ ∘ s)) := by
  let y := φ ∘ s
  let d := s - circ h hh p y
  have est (n : ℕ) : (n : ℝ) * DiscreteIQC.IO.sq y ≤ g * ∑ j ∈ range n, major h y d j := by
    have h1 : (∑ i : Fin p, DiscreteIQC.IO.sq (roll i y n)) ≤
        g * ∑ i : Fin p, DiscreteIQC.IO.sq (roll i s n - sectionMap h n (roll i y n)) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => hp n (roll i s n)
    have h2 (j : Fin n) : (∑ i, (roll i y n j)^2) = DiscreteIQC.IO.sq y :=
      Equiv.sum_comp (Equiv.addRight (j.val : Fin p)) (fun i => (y i)^2)
    simp only [DiscreteIQC.IO.sq,Pi.sub_apply] at h1
    rw [sum_comm,sum_comm (f := fun i j =>
      (roll i s n j - sectionMap h n (roll i y n) j)^2)] at h1
    simp only [h2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
    rw [← Fin.sum_univ_eq_sum_range (major h y d)]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => roll_le h hh s y j) hg.le)
  have ht := (major_lim h y d).cesaro.const_mul g
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  change DiscreteIQC.IO.sq y ≤ g * ((n:ℝ)⁻¹ * ∑ j ∈ range n, major h y d j)
  rw [mul_left_comm, le_inv_mul_iff₀ (by positivity : (0:ℝ) < n)]
  exact est n

theorem fixed_failure [NeZero p] (hh : Summable fun j => ‖h j‖)
    {φ : ℝ → ℝ} {y : Vec p} (hy : Vary y)
    (he : ∀ i, φ (circ h hh p y i) = y i) : Unbounded h φ := by
  intro B hB
  by_contra! hp
  have b := prefix_to_circle hh (φ:=φ) hB hp (circ h hh p y)
  have eq : φ ∘ circ h hh p y = y := funext he
  rw [eq,sub_self,show DiscreteIQC.IO.sq (0 : Vec p) = 0 by simp [DiscreteIQC.IO.sq],mul_zero] at b
  apply (not_lt.mpr b)
  apply (Grid.positive_sq y).mpr
  obtain ⟨i,j,hij⟩ := hy
  rintro rfl
  exact hij rfl

theorem dc_circ [NeZero p] (hh : Summable fun j => ‖h j‖) :
    dc (circ h hh p) (∑' j, h j) := by
  unfold dc
  ext i
  simp [circ]

/-- The generated polygon itself violates every finite prefix gain and
provides a matching-grid CP witness. Here h is the signed plant H = -G. -/
theorem destabilising (hh : Summable fun j => ‖h j‖) (h0 : h 0 = 0)
    (hk : 0 < k) (l : (∑' j, h j) < k⁻¹)
    {π : Order n} {w : Vec n} (hw : Simplex w)
    (hb : ∀ i, 0 ≤ game (circ h hh (n+1)) k⁻¹ π w i) :
    let C := circ h hh (n+1)
    let v := build π w
    let y := output C k⁻¹ (∑' j, h j) v
    let f := phi C k⁻¹ (∑' j, h j) v
    Allowed k f ∧ Vary y ∧ (∀ i, f (C y i) = y i) ∧ Unbounded h f ∧
      Grid.Supported (k • h) (n+1) (n+1) ∧ ¬ Physical h k ∧ Grid.kAS h ≤ k := by
  let C := circ h hh (n+1)
  let v := build π w
  let y := output C k⁻¹ (∑' j, h j) v
  let f := phi C k⁻¹ (∑' j, h j) v
  obtain ⟨hv,r⟩ := construct (dc_circ hh) (inv_pos.mpr hk) l hw hb
  have hf : Allowed k f := by simpa only [inv_inv] using r.admissible
  have cp : Grid.Supported (k • h) (n+1) (n+1) := by
    apply (Grid.theorem6 hh hk).mpr
    refine ⟨f,y,⟨hf.1,fun x z hx => ⟨sub_nonneg.mpr (hf.2 x z hx).1,
      (hf.2 x z hx).2⟩⟩,(Grid.positive_sq y).mpr ?_,r.samples⟩
    obtain ⟨i,j,e⟩ := hv
    intro z
    exact e ((congrFun z i).trans (congrFun z j).symm)
  exact ⟨hf,hv,r.samples,fixed_failure hh hv r.samples,cp,Grid.fails hh hk h0 cp,
    Grid.upper hh hk h0 cp⟩
end Multi.Explicit
