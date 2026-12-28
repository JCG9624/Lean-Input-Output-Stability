import LiftSmooth
noncomputable section
namespace LiftCOP
open Filter Topology
open scoped RealInnerProductSpace
variable {d : ℕ} {k : ℝ} {g : E d → E d} {F : E d → ℝ}

theorem along (h : SmoothConvex k F g) (x v : E d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => F (x + r • v)) ⟪g (x + t • v),v⟫ t := by
  have a := ((hasDerivAt_id' t).smul_const v).const_add x
  rw [one_smul] at a
  have b := (hasGradientAt_iff_hasFDerivAt.mp (h.2.1 (x + t • v))).comp_hasDerivAt t a
  exact b

theorem tangent (h : SmoothConvex k F g) (x y : E d) :
    F x + ⟪g x,y-x⟫ ≤ F y := by
  have lim := (along h x (y-x) 0).tendsto_slope_zero_right
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul] at lim
  apply add_le_of_le_sub_left
  apply le_of_tendsto lim
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
  change 0 < t at ht
  change t < 1 at hu
  rw [inv_mul_le_iff₀ ht]
  have p := h.1.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr hu.le) ht.le
    (sub_add_cancel 1 t)
  rw [sub_smul,one_smul,show x - t • x + t • y = x + t • (y-x) by
    rw [smul_sub]; abel,smul_eq_mul,smul_eq_mul] at p
  linarith

theorem descent (hk : 0 < k) (h : SmoothConvex k F g) (x v : E d) :
    F (x+v) ≤ F x + ⟪g x,v⟫ + k/2 * ‖v‖^2 := by
  let p := fun t : ℝ => ⟪g x,v⟫ * t + (k/2 * ‖v‖^2) * t^2 - F (x+t • v)
  let q := fun t : ℝ => ⟪g x,v⟫ + k*t*‖v‖^2 - ⟪g (x+t • v),v⟫
  have deriv (t : ℝ) : HasDerivAt p (q t) t := by
    have a := (((hasDerivAt_id' t).const_mul ⟪g x,v⟫).add
      (((hasDerivAt_id' t).pow 2).const_mul (k/2 * ‖v‖^2))).sub (along h x v t)
    convert a using 1
    unfold q
    norm_num
    ring
  have pos (t : ℝ) (ht : t ∈ interior (Set.Icc (0:ℝ) 1)) : 0 ≤ q t := by
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have a := lipschitzWith_iff_norm_sub_le.mp h.2.2 (x+t • v) x
    rw [Real.coe_toNNReal _ hk.le,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht0] at a
    have r := (innerBound (g (x+t • v)-g x) v).trans
      (mul_le_mul_of_nonneg_right a (norm_nonneg _))
    rw [inner_sub_left] at r
    unfold q
    linarith
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1)
    (fun t _ => (deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (deriv t).hasDerivWithinAt) pos
  have b := m (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [p] at b
  linarith

theorem weight_of_smooth (hk : 0 < k) (h : SmoothConvex k F g) (x y : E d) :
    F x + weight k g x y ≤ F y := by
  let v := (-k⁻¹) • (g y-g x)
  have a := tangent h x (y+v)
  rw [add_sub_right_comm,inner_add_right] at a
  have b := descent hk h y v
  have eq : ⟪g y,v⟫ - ⟪g x,v⟫ + k/2 * ‖v‖^2 = -(k⁻¹/2 * ‖g y-g x‖^2) := by
    rw [← inner_sub_left]
    unfold v
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
    field_simp
    ring
  unfold weight
  linarith
end LiftCOP
