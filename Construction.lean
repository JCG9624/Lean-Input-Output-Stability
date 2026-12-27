import Translation
noncomputable section
namespace Multi.Explicit
open DiscreteIQC.OZF Finset

variable {p n : ℕ}
/-- Set image removes duplicate abscissae. Label zero is the origin. -/
def knots (s : Vec p) := univ.image (anchor s)
theorem knot (s : Vec p) (i : Fin (p+1)) : anchor s i ∈ knots s :=
  mem_image_of_mem _ (mem_univ i)

/-- Only values at the knots are read. The existing OZF formula is a finite
max/min lookup that avoids selecting representatives at repeated inputs. -/
def ordinate (a : ℝ) (s y : Vec p) (t : ℝ) :=
  interp (a • y) (s - a • y) t / a

def linearGraph (a : ℝ) (s y : Vec p) := polygon (knots s) (ordinate a s y)

structure Recovered (a : ℝ) (s y : Vec p) (φ : ℝ → ℝ) : Prop where
  admissible : Allowed a⁻¹ φ
  samples : ∀ i, φ (s i) = y i
  uniqueValue : ∀ i j, anchor s i = anchor s j → anchor y i = anchor y j
  shape : Fits (knots s) (ordinate a s y) φ

theorem interpolate {a : ℝ} (ha : 0 < a) {s y : Vec p}
    (h : K (a • y) (s - a • y)) : Recovered a s y (linearGraph a s y) := by
  have hf := interp_slope h
  have H : Bounds a⁻¹ (ordinate a s y) := by
    intro u v huv
    have e := hf.2.2 huv
    unfold ordinate
    refine ⟨div_le_div_of_nonneg_right (hf.2.1 huv) ha.le,?_⟩
    rw [← sub_div, inv_mul_eq_div]
    change u - interp _ _ u ≤ v - interp _ _ v at e
    exact div_le_div_of_nonneg_right (by linarith) ha.le
  obtain ⟨b,f⟩ := polygon_spec (knots s) ⟨_,knot s 0⟩ (inv_pos.mpr ha).le H
  have z : linearGraph a s y 0 = 0 := by
    have h0 := f.atKnot _ (knot s 0)
    simpa only [anchor_zero,ordinate,hf.1,zero_div,linearGraph] using h0
  have m (i : Fin p) : linearGraph a s y (s i) = y i := by
    have e := interp_eq h i.succ
    simp only [anchor_succ,Pi.sub_apply,add_sub_cancel] at e
    have t := f.atKnot _ (knot s i.succ)
    simp only [anchor_succ,ordinate,e,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ ha.ne'] at t
    exact t
  have allK (i) : linearGraph a s y (anchor s i) = anchor y i := by
    cases i using Fin.cases <;> simp [z,m]
  exact ⟨⟨z,b⟩,m,fun i j e => by rw [← allK i,← allK j,e],f⟩

variable {C : Vec (n+1) →ₗ[ℝ] Vec (n+1)} {a g : ℝ} {π : Order n} {w : Vec n}

theorem orderedLP (hw : Simplex w) (hb : ∀ i, 0 ≤ game C a π w i) :
    Vary (build π w) ∧ Common (build π w) (residual C a (build π w)) := by
  have m : Monotone (build π w ∘ π) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    apply sub_nonneg.mp
    exact (show 0 ≤ diff π (build π w) i by rw [rightInv]; exact hw.1 i)
  have r : Monotone (residual C a (build π w) ∘ π) :=
    Fin.monotone_iff_le_succ.mpr fun i => sub_nonneg.mp (hb i)
  constructor
  · rw [varying π,rightInv]
    intro e
    have h := hw.2
    simp [e] at h
  intro i j
  rcases le_total (π.symm i) (π.symm j) with h|h
  · left;simpa using And.intro (m h) (r h)
  right;simpa using And.intro (m h) (r h)

def output (C : Vec (n+1) →ₗ[ℝ] Vec (n+1)) (a g : ℝ) (v : Vec (n+1)) :=
  moved v (mid v (roots (residual C a v) (a-g)))

def phi (C : Vec (n+1) →ₗ[ℝ] Vec (n+1)) (a g : ℝ) (v : Vec (n+1)) :=
  linearGraph a (C (output C a g v)) (output C a g v)

theorem any_shift (hg : dc C g) (ha : 0 < a) (l : g < a)
    (hw : Simplex w) (hb : ∀ i, 0 ≤ game C a π w i)
    (c : ℝ) (hc : let v := build π w
                  let z := roots (residual C a v) (a-g)
                  c ∈ Set.Icc (lower v z) (upper v z)) :
    let y := moved (build π w) c
    Vary y ∧ Recovered a (C y) y (linearGraph a (C y) y) := by
  obtain ⟨⟨i,j,t⟩,o⟩ := orderedLP hw hb
  exact ⟨⟨i,j,by rw [moved_at,moved_at];exact fun e => t (by linarith)⟩,
    interpolate ha ((graph_iff_interval hg ha l o c).mpr hc)⟩

/-- Theorem 6 with prescribed order, increments, midpoint and interpolant. -/
theorem construct (hg : dc C g) (ha : 0 < a) (l : g < a)
    (hw : Simplex w) (hb : ∀ i, 0 ≤ game C a π w i) :
    let v := build π w
    let y := output C a g v
    Vary y ∧ Recovered a (C y) y (phi C a g v) :=
  any_shift hg ha l hw hb _ (midpoint (sub_pos.mpr l) (orderedLP hw hb).2)

end Multi.Explicit
