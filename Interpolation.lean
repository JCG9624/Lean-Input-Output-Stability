import Extension
noncomputable section
namespace Dim
open Finset
variable {d : ℕ} {F : V d → ℝ} {a : ℝ}

theorem tangent {D Q : ℝ} (hq : 0 ≤ Q) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t*(D+t*Q)) :
    0 ≤ D := by
  by_contra! hd
  let t := min 1 (-D/(Q+1))
  have ht : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
  have t1 : t ≤ 1 := min_le_left _ _
  have u := (le_div_iff₀ (show 0 < Q+1 by linarith)).mp
    (show t ≤ -D/(Q+1) from min_le_right _ _)
  linarith [(mul_nonneg_iff_of_pos_left ht).mp (h t ht t1)]

theorem optimal (ha : 0 < a) (hv : Conv F) {s x : V d}
    (m : ∀ z, obj F a s x ≤ obj F a s z) :
    Supports F x (a⁻¹ • (s-x)) := by
  intro z
  have q : 0 ≤ energy z x := sum_nonneg fun _ _ => sq_nonneg _
  have b : 0 ≤ 2*a*(F z-F x) - 2*edge x (s-x) z := by
    apply tangent q
    intro t ht hu
    have e : energy s (x+t • (z-x)) = energy s x -
        2*t*edge x (s-x) z + t^2*energy z x := by
      unfold energy edge
      rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
    have l := m (x+t • (z-x))
    unfold obj at l
    rw [e] at l
    linarith [mul_le_mul_of_nonneg_left (hv x z t ht.le hu) (show 0 ≤ 2*a by positivity)]
  have e : edge x (a⁻¹ • (s-x)) z = edge x (s-x) z / a := by
    simp only [edge,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum];rw [inv_mul_eq_div]
  rw [e,← le_sub_iff_add_le', div_le_iff₀ ha]
  linarith

theorem unique {x y u v : V d} (ha : 0 < a) (hy : Supports F x y)
    (hv : Supports F u v) (e : x+a • y = u+a • v) : y = v := by
  have m : 0 ≤ ∑ i, -(a*(y i-v i)^2) := by
    have r : -(edge x y u + edge u v x) = ∑ i, -(a*(y i-v i)^2) := by
      unfold edge
      rw [← sum_add_distrib,← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      have l := congrFun e i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at l
      linear_combination (y i-v i)*l
    linarith [hy u,hv x]
  rw [sum_neg_distrib,neg_nonneg] at m
  have b (i : Fin d) (_ : i ∈ univ) : 0 ≤ a*(y i-v i)^2 := mul_nonneg ha.le (sq_nonneg _)
  have eq := (sum_eq_zero_iff_of_nonneg b).mp (le_antisymm m (sum_nonneg b))
  funext i
  have h := (mul_eq_zero.mp (eq i (mem_univ i))).resolve_left ha.ne'
  nlinarith

theorem support_perm {I : Type} [Fintype I] {X Y : I → V d}
    (h : ∀ i, Supports F (X i) (Y i)) : Criteria X Y := by
  intro σ
  have e := sum_le_sum (s:=univ) (fun i _ => h i (X (σ i)))
  rw [sum_add_distrib,Equiv.sum_comp σ (fun i => F (X i))] at e
  unfold cost
  simpa using e

/-- The graph extends to a total map satisfying the transformed cyclic
monotonicity condition on every finite record, with the specified value at 0. -/
theorem extend {I : Type} [Fintype I] [Nonempty I] {s y : I → V d}
    (ha : 0 < a) (o : I) (hs : s o = 0) (hy : y o = 0)
    (h : Criteria (fun i => s i - a • y i) y) :
    ∃ f, Allowed a f ∧ ∀ i, f (s i) = y i := by
  obtain ⟨F,hc,hv,b⟩ := envelope h
  have z := b o
  simp only [hs,hy,smul_zero,sub_zero] at z
  choose X hx using minimize ha hc z
  let f := fun t => a⁻¹ • (t-X t)
  have hf (t) : Supports F (X t) (f t) := optimal ha hv (hx t)
  have eq (t) : X t + a • f t = t := by simp [f,smul_inv_smul₀ ha.ne']
  have samples (i) : f (s i) = y i :=
    unique ha (hf _) (b i) (by rw [eq,sub_add_cancel])
  refine ⟨f,⟨by simpa [hs,hy] using samples o,?_⟩,samples⟩
  intro n t
  apply support_perm (F:=F)
  intro i
  rw [show t i - a • f (t i) = X (t i) from sub_eq_of_eq_add (eq _).symm]
  exact hf _
end Dim
