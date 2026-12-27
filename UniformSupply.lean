import MatrixLMI

/-! Extend a strict inequality on the zero-disturbance subspace by compactness. -/
noncomputable section
namespace DiscreteIQC.Converse.LMI
open Set
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

theorem uniform_supply (f t w : U → ℝ)
    (cf : Continuous f) (ct : Continuous t) (cw : Continuous w)
    (nt : ∀ z, 0 ≤ t z) (nw : ∀ z, 0 ≤ w z)
    (sf : ∀ (a : ℝ) z, f (a • z) = a^2*f z)
    (st : ∀ (a : ℝ) z, t (a • z) = a^2*t z)
    (sw : ∀ (a : ℝ) z, w (a • z) = a^2*w z)
    (neg : ∀ z, z ≠ 0 → w z = 0 → f z < 0) :
    ∃ ε H : ℝ, 0 < ε ∧ 0 < H ∧ ∀ z, f z ≤ H*w z - ε*t z := by
  let := FiniteDimensional.proper ℝ U
  let I := {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2}
  let : Nonempty I := ⟨⟨(1,1),one_pos,one_pos⟩⟩
  let A := fun p : I => {z : U | f z + p.val.1*t z < p.val.2*w z}
  have op (p : I) : IsOpen (A p) :=
    isOpen_lt (cf.add (continuous_const.mul ct)) (continuous_const.mul cw)
  have cover : Metric.sphere (0 : U) 1 ⊆ ⋃ p, A p := by
    intro z hz
    have nz : z ≠ 0 := by intro e; simp [e] at hz
    apply mem_iUnion.mpr
    rcases (nw z).eq_or_lt with eq|pos
    · have h := neg z nz eq.symm
      let a := -f z / (t z+1)
      have hp : 0 < t z + 1 := by linarith [nt z]
      have ha : 0 < a := div_pos (neg_pos.mpr h) hp
      refine ⟨⟨(a,1),ha,one_pos⟩,?_⟩
      change f z + a*t z < 1*w z
      have e : a*(t z+1) = -f z := div_mul_cancel₀ _ hp.ne'
      linarith
    · let b := (|f z + t z|+1)/w z
      have hb : 0 < b := by unfold b; positivity
      refine ⟨⟨(1,b),one_pos,hb⟩,?_⟩
      change f z + 1*t z < b*w z
      rw [show b*w z = |f z + t z|+1 from div_mul_cancel₀ _ pos.ne']
      linarith [le_abs_self (f z+t z)]
  have dir : Directed (· ⊆ ·) A := by
    intro p q
    let r : I := ⟨(min p.val.1 q.val.1,max p.val.2 q.val.2),
      lt_min p.property.1 q.property.1,lt_max_of_lt_left p.property.2⟩
    have sub (i : I) (a : r.val.1 ≤ i.val.1) (b : i.val.2 ≤ r.val.2) : A i ⊆ A r := by
      intro z hz
      exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right a (nt z)) _)
        (lt_of_lt_of_le hz (mul_le_mul_of_nonneg_right b (nw z)))
    exact ⟨r,sub p (min_le_left _ _) (le_max_left _ _),sub q (min_le_right _ _) (le_max_right _ _)⟩
  obtain ⟨p,h⟩ := (isCompact_sphere (0 : U) 1).elim_directed_cover A op cover dir
  refine ⟨p.val.1,p.val.2,p.property.1,p.property.2,?_⟩
  intro z
  by_cases hz : z = 0
  · subst z
    have a := sf 0 0
    have b := st 0 0
    have c := sw 0 0
    simp at a b c
    simp [a,b,c]
  let a := ‖z‖⁻¹
  have ha : 0 < a^2 := by unfold a; positivity
  have s : a • z ∈ Metric.sphere (0 : U) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (by unfold a; positivity : 0 < a)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  have v : f (a • z) + p.val.1*t (a • z) < p.val.2*w (a • z) := h s
  rw [sf,st,sw] at v
  apply le_of_mul_le_mul_left _ ha
  linarith only [v]
end DiscreteIQC.Converse.LMI
