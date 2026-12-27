import Destabilising
noncomputable section
namespace Multi.Explicit
open DiscreteIQC DiscreteIQC.OZF DiscreteIQC.IO DiscreteIQC.IO.Periodic

variable {n p : ℕ} {a g k : ℝ} {s y : Vec p} {f : ℝ → ℝ}

theorem Recovered.anchor_value (r : Recovered a s y f) (i : Fin (p+1)) :
    f (anchor s i) = anchor y i := by
  cases i using Fin.cases
  · simpa only [anchor_zero] using r.admissible.1
  · simpa only [anchor_succ] using r.samples _

/-- Paper formula with the original sample labels, including label zero. -/
theorem Recovered.affine (r : Recovered a s y f) (i j : Fin (p+1))
    (hij : anchor s i < anchor s j)
    (next : ∀ m, anchor s i < anchor s m → anchor s j ≤ anchor s m)
    (t : ℝ) (lo : anchor s i ≤ t) (hi : t ≤ anchor s j) :
    f t = anchor y i + (anchor y j - anchor y i)/(anchor s j - anchor s i) *
      (t - anchor s i) := by
  have gap : ∀ z ∈ knots s, anchor s i < z → anchor s j ≤ z := by
    intro z hz
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hz
    exact next m
  rw [r.shape.segment _ (knot s i) _ (knot s j) hij gap t lo hi,
    ← r.shape.atKnot _ (knot s i), ← r.shape.atKnot _ (knot s j),
    r.anchor_value i,r.anchor_value j]

/-- DC below the reciprocal slope excludes nonzero constant solutions. -/
theorem nonconstant {C : Vec (n+1) →ₗ[ℝ] Vec (n+1)} {u : Vec (n+1)}
    {φ : ℝ → ℝ} (hg : dc C g) (hk : 0 < k) (l : g < k⁻¹)
    (hf : Allowed k φ) (hn : u ≠ 0) (he : ∀ i, φ (C u i) = u i) : Vary u := by
  by_contra h
  unfold Vary at h
  push Not at h
  let t := u 0
  have et : u = t • (1 : Vec (n+1)) := by ext i; simp [t,h i 0]
  have nt : t ≠ 0 := by intro e; rw [e,zero_smul] at et; exact hn et
  have ec : C u 0 = t*g := by
    unfold dc at hg
    rw [et,map_smul,hg]
    simp
  have e : φ (t*g) = t := by rw [← ec];exact he 0
  have kg : g*k < 1 := by rw [← one_div] at l; exact (lt_div_iff₀ hk).mp l
  rcases le_total 0 (t*g) with b|b
  · obtain ⟨m,q⟩ := hf.2 _ _ b
    rw [hf.1,e] at m q
    have lt := mul_lt_mul_of_pos_left kg (lt_of_le_of_ne m nt.symm)
    linarith
  obtain ⟨m,q⟩ := hf.2 _ _ b
  rw [hf.1,e] at m q
  have lt := mul_lt_mul_of_neg_left kg (lt_of_le_of_ne m nt)
  linarith

/-- One statement linking the matching-grid CP condition and the order LP.
Use 'destabilising' on the returned LP data to obtain the actual polygon. -/
theorem grid_iff_lp {h : ℕ → ℝ} (hh : Summable fun j => ‖h j‖)
    (hk : 0 < k) (l : (∑' j, h j) < k⁻¹) :
    Grid.Supported (k • h) (n+1) (n+1) ↔
      ∃ π : Order n, Primal (game (circ h hh (n+1)) k⁻¹ π) := by
  rw [Grid.theorem6 hh hk, ← cycle_iff (dc_circ hh) (inv_pos.mpr hk) l, inv_inv]
  constructor
  · rintro ⟨φ,u,⟨z,b⟩,hn,e⟩
    have hf : Allowed k φ := ⟨z,fun x y hxy =>
      ⟨sub_nonneg.mp (b x y hxy).1,(b x y hxy).2⟩⟩
    exact ⟨φ,u,hf,nonconstant (dc_circ hh) hk l hf ((Grid.positive_sq u).mp hn) e,e⟩
  rintro ⟨φ,u,⟨z,b⟩,⟨i,j,ne⟩,e⟩
  refine ⟨φ,u,⟨z,fun x y hxy => ⟨sub_nonneg.mpr (b x y hxy).1,
    (b x y hxy).2⟩⟩,(Grid.positive_sq u).mpr ?_,e⟩
  intro eq
  exact ne ((congrFun eq i).trans (congrFun eq j).symm)
end Multi.Explicit
