import LiftEndpoints
noncomputable section
namespace LiftCOP
open Finset
open scoped RealInnerProductSpace
variable {d : ℕ} {k : ℝ} {f : MapD d}

def eu (f : MapD d) (x : E d) : E d := WithLp.toLp 2 (f x.ofLp)

-- The extra norm square telescopes on any closed walk.
def weight (k : ℝ) (g : E d → E d) (x y : E d) :=
  ⟪g x, y-x⟫ + k⁻¹ / 2 * ‖g y-g x‖^2

theorem transform (x y : E d) :
    Dim.edge (x.ofLp - k⁻¹ • f x.ofLp) (f x.ofLp) (y.ofLp - k⁻¹ • f y.ofLp) =
    weight k (eu f) x y + k⁻¹ / 2 * ‖eu f x‖^2 - k⁻¹ / 2 * ‖eu f y‖^2 := by
  simp only [weight, Dim.edge, PiLp.inner_apply, Real.inner_apply, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp [eu]
  ring

def SupportsOn (w : E d → E d → ℝ) (s : Finset (E d)) (b : E d → ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, b x + w x y ≤ b y

def Transformed (k : ℝ) (f : MapD d) :=
  ∀ n (s : Fin n → Dim.V d), Dim.Criteria (fun i => s i - k⁻¹ • f (s i)) (f ∘ s)

theorem localPotential (a : Transformed k f) (s : Finset (E d)) :
    ∃ b, SupportsOn (weight k (eu f)) s b := by
  classical
  let t := fun i : Fin s.card => (s.equivFin.symm i).val.ofLp
  let X := fun i => t i - k⁻¹ • f (t i)
  obtain ⟨b,h⟩ := Dim.potentials (w := fun i j => Dim.edge (X i) (f (t i)) (X j))
    (fun i => by simp [Dim.edge]) (a _ t)
  refine ⟨fun x => (if hx : x ∈ s then b (s.equivFin ⟨x,hx⟩) else 0) +
    k⁻¹ / 2 * ‖eu f x‖^2, ?_⟩
  intro x hx y hy
  simp only [hx,hy, dite_true]
  have p := h (s.equivFin ⟨x,hx⟩) (s.equivFin ⟨y,hy⟩)
  simp only [X,t,Equiv.symm_apply_apply,transform] at p
  linarith

-- Lower bounds on potential differences forced by some finite collection of edges.
def levels (w : E d → E d → ℝ) (x : E d) : Set ℝ :=
  {r | ∃ s, ∀ b, SupportsOn w s b → b 0 + r ≤ b x}

theorem globalPotential (w : E d → E d → ℝ)
    (h : ∀ s, ∃ b, SupportsOn w s b) :
    ∃ F : E d → ℝ, ∀ x y, F x + w x y ≤ F y := by
  classical
  have ne (x) : (levels w x).Nonempty :=
    ⟨w 0 x,{0,x},fun _ hb => hb 0 (by simp) x (by simp)⟩
  have bd (x) : BddAbove (levels w x) := by
    refine ⟨-w x 0,?_⟩
    rintro r ⟨s,hs⟩
    obtain ⟨b,hb⟩ := h (insert 0 (insert x s))
    have p := hs b (fun i hi j hj => hb i (by simp [hi]) j (by simp [hj]))
    linarith [hb x (by simp) 0 (by simp)]
  refine ⟨fun x => sSup (levels w x),fun x y => ?_⟩
  apply le_sub_iff_add_le.mp
  apply csSup_le (ne x)
  rintro r ⟨s,hs⟩
  apply le_sub_iff_add_le.mpr
  apply le_csSup (bd y)
  refine ⟨insert x (insert y s),fun b hb => ?_⟩
  have p := hs b (fun i hi j hj => hb i (by simp [hi]) j (by simp [hj]))
  linarith [hb x (by simp) y (by simp)]

theorem potential_iff : Transformed k f ↔
    ∃ F : E d → ℝ, ∀ x y, F x + weight k (eu f) x y ≤ F y := by
  constructor
  · intro a
    exact globalPotential _ (localPotential a)
  rintro ⟨F,h⟩
  intro n s σ
  let t : Fin n → E d := fun i => WithLp.toLp 2 (s i)
  let b := fun i => F (t i) - k⁻¹ / 2 * ‖eu f (t i)‖^2
  unfold Dim.cost
  apply le_trans (b := ∑ i, (b (σ i) - b i))
  · apply sum_le_sum
    intro i _
    change Dim.edge ((t i).ofLp - k⁻¹ • f (t i).ofLp) (f (t i).ofLp)
      ((t (σ i)).ofLp - k⁻¹ • f (t (σ i)).ofLp) ≤ _
    rw [transform]
    unfold b
    linarith [h (t i) (t (σ i))]
  rw [sum_sub_distrib,Equiv.sum_comp σ,sub_self]
end LiftCOP
