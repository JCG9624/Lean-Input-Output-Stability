import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Ring

/-!
# Discrete-time Kalman–Yakubovich–Popov lemma

Lean 4.36.0 and mathlib v4.36.0. No local project imports.
The strict converse follows the separation strategy of A. Rantzer,
"On the Kalman–Yakubovich–Popov lemma", Systems & Control Letters 28
(1996), 7–10. Here covariance factors come from a finite convex combination,
and orthogonal modes are obtained from the real symmetric part.
The non-strict conclusion uses compactness and finite-horizon reachability.

The main results are strict_kyp, nonstrict_kyp, strict_resolvent_kyp and
nonstrict_resolvent_kyp in DiscreteIQC.KYP. The state update is Ax + Bu.
The sign convention is Q(x,u) + P(Ax+Bu) - P(x) < 0 or ≤ 0.
No sign is imposed on P. Vectors and quadratic forms are real.
-/

noncomputable section
namespace DiscreteIQC.KYP

/-! ## Real unit-circle graph and forward implication -/
section Part0
variable {X U : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
  (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (Q : QuadraticForm ℝ (X × U))

/-- No unit-circle eigenvalue of A, encoded over the reals. -/
def Regular : Prop :=
  ∀ a b : ℝ, a^2 + b^2 = 1 → ∀ x y : X,
    A x = a • x - b • y → A y = b • x + a • y → x = 0 ∧ y = 0

/-- At z = a + ib, x + iy is the state phasor and u + iv the input.
Under Regular, the state phasor is uniquely determined in finite dimensions. -/
def StrictFDI : Prop :=
  ∀ a b : ℝ, a^2 + b^2 = 1 → ∀ (x y : X) (u v : U),
    A x + B u = a • x - b • y → A y + B v = b • x + a • y →
    (u ≠ 0 ∨ v ≠ 0) → Q (x,u) + Q (y,v) < 0

/-- P is an unrestricted real quadratic form. -/
def StrictLMI : Prop :=
  ∃ P : QuadraticForm ℝ X, ∀ (x : X) (u : U), (x,u) ≠ (0 : X × U) →
    Q (x,u) + P (A x + B u) - P x < 0

/-- Full statement for a given finite-dimensional system. -/
def StrictKYP [FiniteDimensional ℝ X] [FiniteDimensional ℝ U] : Prop :=
  Regular A → (StrictFDI A B Q ↔ StrictLMI A B Q)

theorem rotation (P : QuadraticForm ℝ X) (x y : X) (a b : ℝ)
    (hab : a^2 + b^2 = 1) :
    P (a • x - b • y) + P (b • x + a • y) = P x + P y := by
  let L : LinearMap.BilinForm ℝ X := P.associatedHom ℝ
  have ev (z : X) : P z = L z z := (QuadraticMap.associated_eq_self_apply ℝ P z).symm
  simp only [ev, map_sub, map_add, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have e := congrArg (fun t : ℝ => t * (L x x + L y y)) hab
  linarith only [e]

theorem lmi_implies_fdi (h : StrictLMI A B Q) : StrictFDI A B Q := by
  obtain ⟨P, hs⟩ := h
  intro a b hab x y u v hx hy hn
  have weak (s : X) (w : U) : Q (s,w) + P (A s + B w) - P s ≤ 0 := by
    by_cases hz : (s,w) = (0 : X × U)
    · have h₁ : s = 0 := congrArg Prod.fst hz
      have h₂ : w = 0 := congrArg Prod.snd hz
      subst s w
      rw [hz]
      simp
    · exact (hs s w hz).le
  have total : (Q (x,u) + P (A x + B u) - P x) +
      (Q (y,v) + P (A y + B v) - P y) < 0 + 0 := by
    rcases hn with hu | hv
    · exact add_lt_add_of_lt_of_le (hs x u (fun he => hu (congrArg Prod.snd he))) (weak y v)
    · exact add_lt_add_of_le_of_lt (weak x u) (hs y v (fun he => hv (congrArg Prod.snd he)))
  rw [hx, hy] at total
  linarith only [total, rotation P x y a b hab]
end Part0

/-! ## Gram matching and real rotation pairs -/
section Part1
open Finset
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem match_gram {ι : Type} [Fintype ι] (f g : ι → E)
    (h : ∀ i j, ⟪f i, f j⟫_ℝ = ⟪g i, g j⟫_ℝ) :
    ∃ T : E ≃ₗᵢ[ℝ] E, ∀ i, T (f i) = g i := by
  classical
  suffices ∀ s : Finset ι, ∃ T : E ≃ₗᵢ[ℝ] E, ∀ i ∈ s, T (f i) = g i by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨T,hT⟩ := ih
    let K := (ℝ ∙ (T (f i) - g i))ᗮ
    refine ⟨T.trans K.reflection, ?_⟩
    intro j hj
    change K.reflection (T (f j)) = _
    rcases mem_insert.mp hj with rfl|hj
    · apply Submodule.reflection_sub
      rw [T.norm_map]
      have he := h j j
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
      nlinarith [norm_nonneg (f j), norm_nonneg (g j)]
    · rw [← hT j hj]
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,
        T.inner_map_map, hT j hj,h,sub_self]

/-- Real rotation pairs, counted with double multiplicity. -/
theorem rotations (T : E ≃ₗᵢ[ℝ] E) (n : ℕ) (hn : Module.finrank ℝ E = n) :
    ∃ (e v : OrthonormalBasis (Fin n) ℝ E) (a b : Fin n → ℝ),
    ∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      T (e i) = a i • e i - b i • v i ∧ T (v i) = b i • e i + a i • v i := by
  classical
  let S : E →ₗ[ℝ] E := (2:ℝ)⁻¹ • (T.toLinearEquiv.toLinearMap + T.symm.toLinearEquiv.toLinearMap)
  have hs : S.IsSymmetric := by
    intro x y
    change ⟪(2:ℝ)⁻¹ • (T x + T.symm x), y⟫_ℝ = ⟪x,(2:ℝ)⁻¹ • (T y + T.symm y)⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
      T.inner_map_eq_flip,T.symm.inner_map_eq_flip,T.symm_symm,add_comm]
  let e := hs.eigenvectorBasis hn
  let a := hs.eigenvalues hn
  let d := fun i => a i • e i - T (e i)
  have inv (i) : T.symm (e i) = a i • e i + d i := by
    have eq := hs.apply_eigenvectorBasis hn i
    change (2:ℝ)⁻¹ • (T (e i) + T.symm (e i)) = a i • e i at eq
    have t := congrArg (fun x : E => (2:ℝ) • x) eq
    rw [smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at t
    change _ = (2:ℝ) • (a i • e i) at t
    rw [two_smul] at t
    unfold d
    rw [← add_sub_assoc,← t]
    abel
  have te (i) : T (e i) = a i • e i - d i := (sub_sub_cancel _ _).symm
  have td (i) : T (d i) = (1 - a i ^ 2) • e i + a i • d i := by
    have t := congrArg T (inv i)
    rw [T.apply_symm_apply,map_add,map_smul,te,smul_sub,smul_smul] at t
    rw [sub_smul,one_smul,sq]
    exact by rw [← sub_eq_iff_eq_add'.mpr t]; abel
  have skew (i j) : ⟪d i,e j⟫_ℝ = -⟪e i,d j⟫_ℝ := by
    have h := T.inner_map_eq_flip (e i) (e j)
    have k := T.symm.inner_map_eq_flip (e i) (e j)
    rw [te,inv,inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right] at h
    rw [T.symm_symm,inv,te,inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right] at k
    linarith
  have dd (i j) : ⟪d i,d j⟫_ℝ = (1 - a i ^ 2) * ⟪e i,e j⟫_ℝ := by
    have h := T.inner_map_eq_flip (d i) (e j)
    have k := T.inner_map_eq_flip (e i) (e j)
    rw [td,inv,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right] at h
    rw [te,inv,inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,skew] at k
    by_cases hij : i = j
    · subst j; linarith
    have he : ⟪e i,e j⟫_ℝ = 0 := e.orthonormal.2 hij
    have hm : (a i - a j) * ⟪d i,e j⟫_ℝ = 0 := by
      have l := T.inner_map_map (e i) (e j)
      rw [te i,te j] at l
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,he,skew] at l
      rw [he,skew] at h
      rw [skew]
      linarith
    linarith
  let b := fun i => ‖d i‖
  have sqb (i) : b i ^ 2 = 1 - a i ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq,e.orthonormal.1,one_pow,mul_one,b] using dd i i
  let v := fun i => if d i = 0 then e i else (b i)⁻¹ • d i
  have hv : Orthonormal ℝ v := by
    constructor
    · intro i
      unfold v
      split
      · exact e.orthonormal.1 i
      · rename_i hi
        rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
    intro i j hij
    have he := e.orthonormal.2 hij
    have hd := dd i j
    rw [he,mul_zero] at hd
    change ⟪v i,v j⟫_ℝ = 0
    by_cases hi : d i = 0
    · have hh := skew i j
      simp [hi] at hh
      simp [v,hi,he,real_inner_smul_right,hh,apply_ite (fun z => ⟪e i,z⟫_ℝ)]
    by_cases hj : d j = 0
    · simp [v,hi,hj,real_inner_smul_left,skew]
    simp [v,hi,hj,real_inner_smul_left,real_inner_smul_right,hd]
  let V := OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simp [hn])).ge
  refine ⟨e,V,a,b,fun i => ⟨by linarith [sqb i],?_⟩⟩
  have vi : V i = v i := by simp [V]
  rw [vi,te i]
  by_cases hi : d i = 0
  · simp [v,hi,b,te i]
  have hb : b i ≠ 0 := norm_ne_zero_iff.mpr hi
  rw [show v i = (b i)⁻¹ • d i by simp [v,hi],smul_inv_smul₀ hb,map_smul,td,
    ← sqb,sq,← smul_smul,smul_add,inv_smul_smul₀ hb,smul_comm (b i)⁻¹ (a i)]
  exact ⟨rfl,rfl⟩
end Part1

/-! ## Compact separation and finite factored witnesses -/
section Part2
open Finset
open scoped InnerProductSpace
section Hull
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {s : Set V} {x : V}

theorem finite_mix (hx : x ∈ convexHull ℝ s) :
    ∃ n ≤ Module.finrank ℝ V + 1, ∃ (w : Fin n → ℝ) (z : Fin n → V),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ s) ∧ ∑ i, w i • z i = x := by
  obtain ⟨ι,fi,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) _),w ∘ e,z ∘ e,
    fun i => hw _,(e.sum_comp w).trans hs,fun i => hz ⟨_,rfl⟩,?_⟩
  exact (e.sum_comp (fun i => w i • z i)).trans he

set_option linter.deprecated false in
theorem compact_hull (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let F := fun n : ℕ => fun p : stdSimplex ℝ (Fin n) × (Fin n → s) =>
    ∑ i, p.1.val i • (p.2 i).val
  have eq : convexHull ℝ s = ⋃ n ∈ range (Module.finrank ℝ V + 2), Set.range (F n) := by
    ext v
    simp only [Set.mem_iUnion,Set.mem_range,mem_range,exists_prop]
    constructor
    · intro hv
      obtain ⟨n,hn,w,z,hw,hsum,hz,he⟩ := finite_mix hv
      exact ⟨n,by omega,(⟨w,fun i => (hw i).le,hsum⟩,fun i => ⟨z i,hz i⟩),he⟩
    rintro ⟨n,_,⟨w,z⟩,rfl⟩
    exact mem_convexHull_of_exists_fintype w.val (fun i => (z i).val)
      w.property.1 w.property.2 (fun i => (z i).property) rfl
  rw [eq]
  apply Finset.isCompact_biUnion
  intro n _
  apply isCompact_range
  unfold F
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

end Hull

variable {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type} [Fintype ι]

theorem expandQ (Q : QuadraticForm ℝ V) (w : ι → V) (c : ι → ℝ) :
    Q (∑ i, c i • w i) =
      ∑ i, ∑ j, (c i * c j) * Q.associatedHom ℝ (w i) (w j) := by
  let L : LinearMap.BilinForm ℝ V := Q.associatedHom ℝ
  have ev (z : V) : Q z = L z z := (QuadraticMap.associated_eq_self_apply ℝ Q z).symm
  rw [ev]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    mul_sum,mul_assoc,L]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem qcont {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (Q : QuadraticForm ℝ V) (e : F →ₗ[ℝ] V) : Continuous fun x => Q (e x) := by
  let b := Module.finBasis ℝ F
  have eq (x : F) : Q (e x) =
      ∑ i, ∑ j, (b.coord i x * b.coord j x) * Q.associatedHom ℝ (e (b i)) (e (b j)) := by
    rw [← expandQ Q (fun i => e (b i)) (fun i => b.coord i x)]
    have h := congrArg e (b.sum_repr x)
    rw [map_sum] at h
    simp only [map_smul] at h
    rw [← h]
    rfl
  simp_rw [eq]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((b.coord i).continuous_of_finiteDimensional.mul
      (b.coord j).continuous_of_finiteDimensional).mul continuous_const

/-- A compact normalised alternative. The extra point enforces a positive
coefficient on the supply. The dual PSD matrix is returned in factored form. -/
theorem alternative [FiniteDimensional ℝ V] (R : ι → QuadraticForm ℝ V)
    (Q : QuadraticForm ℝ V)
    (dual : ∀ (n : ℕ) (w : Fin n → V), (∃ i, w i ≠ 0) →
      (∀ j, ∑ i, R j (w i) = 0) → ∑ i, Q (w i) < 0) :
    ∃ c : ι → ℝ, ∀ z : V, z ≠ 0 → Q z + ∑ j, c j * R j z < 0 := by
  classical
  let e := (Module.finBasis ℝ V).equivFun.symm
  let m := fun z : V => ((fun i => R i z), Q z)
  let p : (ι → ℝ) × ℝ := (0,-1)
  let s := insert p ((fun x => m (e x)) '' Metric.sphere 0 1)
  have sc : IsCompact s := by
    apply IsCompact.insert
    exact (isCompact_sphere _ _).image ((continuous_pi fun i => qcont (R i) e.toLinearMap).prodMk
      (qcont Q e.toLinearMap))
  have hz : 0 ∉ convexHull ℝ s := by
    intro hh
    obtain ⟨n,_,t,y,ht,hs,hy,he⟩ := finite_mix hh
    have split (i : Fin n) : ∃ (z : V) (b : ℝ), 0 ≤ b ∧ (b = 0 → z ≠ 0) ∧
        t i • y i = m z + b • p := by
      rcases hy i with hp|⟨x,hx,ha⟩
      · refine ⟨0,t i,(ht i).le,fun h => ((ht i).ne' h).elim,?_⟩
        rw [hp,show m 0 = 0 by ext <;> simp [m],zero_add]
      refine ⟨Real.sqrt (t i) • e x,0,le_rfl,fun _ => smul_ne_zero
        (Real.sqrt_pos.mpr (ht i)).ne' ?_,?_⟩
      · intro h
        have h0 := e.injective (h.trans (map_zero e).symm)
        simp [h0] at hx
      rw [← ha,zero_smul,add_zero]
      ext <;> simp [m,QuadraticMap.map_smul,Real.mul_self_sqrt (ht i).le]
    choose w b hb hw heq using split
    simp_rw [heq] at he
    have bal (j : ι) : ∑ i, R j (w i) = 0 := by
      have h := congrArg (fun z : (ι → ℝ) × ℝ => z.1 j) he
      simpa [Prod.fst_sum,sum_apply,m,p] using h
    have val : (∑ i, Q (w i)) = ∑ i, b i := by
      have h := congrArg Prod.snd he
      simpa [Prod.snd_sum,m,p,sum_add_distrib,← sub_eq_add_neg,sub_eq_zero] using h
    have nn := sum_nonneg (s := univ) fun i _ => hb i
    by_cases hn : ∃ i, w i ≠ 0
    · exact (dual n w hn bal).not_ge (val.symm ▸ nn : 0 ≤ ∑ i, Q (w i))
    push Not at hn
    simp [hn] at val
    obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, t j ≠ 0 by rw [hs];norm_num)
    exact hw i (le_antisymm ((single_le_sum (fun j _ => hb j) (mem_univ i)).trans val.ge) (hb i)) (hn i)
  obtain ⟨f,r,hr,hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (compact_hull sc).isClosed hz
  rw [map_zero] at hr
  have pos (x) (hx : x ∈ s) : 0 < f x := hr.trans (hf x (subset_convexHull ℝ _ hx))
  have hp := pos p (Set.mem_insert _ _)
  let g : (ι → ℝ) →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inl ℝ _ ℝ)
  let d := fun j => g (Pi.basisFun ℝ ι j)
  have rep (x : ι → ℝ) : f (x,0) = ∑ j, d j * x j := by
    have h := congrArg g ((Pi.basisFun ℝ ι).sum_repr x)
    change g x = _
    simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,d,mul_comm] using h.symm
  refine ⟨fun j => -d j / f p,fun z hz => ?_⟩
  let a := ‖e.symm z‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr fun h => hz (e.symm.injective
    (h.trans (map_zero e.symm).symm)))
  have hmem : a • e.symm z ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact inv_mul_cancel₀ (inv_pos.mp ha).ne'
  have h := pos _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hmem))
  rw [map_smul,e.apply_symm_apply,show m (a • z) = (a*a) • m z by
    ext <;> simp [m,QuadraticMap.map_smul],map_smul,smul_eq_mul] at h
  have hv := pos_of_mul_pos_right h (mul_self_nonneg _)
  rw [show m z = ((fun i => R i z),0) - Q z • p by ext <;> simp [m,p],
    map_sub,rep,map_smul,smul_eq_mul] at hv
  simp only [div_mul_eq_mul_div,neg_mul,sum_neg_distrib,← sum_div]
  rw [neg_div,← sub_eq_add_neg,sub_neg,lt_div_iff₀ hp]
  exact sub_pos.mp hv
end Part2

/-! ## The covariance identity and the spectral contradiction -/
section Part3
open Finset
open scoped InnerProductSpace
variable {V X : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]
  {n : ℕ}

abbrev Col (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem trace_change (Q : QuadraticForm ℝ V) (W : Col n →ₗ[ℝ] V)
    (e f : OrthonormalBasis (Fin n) ℝ (Col n)) :
    ∑ i, Q (W (e i)) = ∑ j, Q (W (f j)) := by
  have ex (i) : Q (W (e i)) = ∑ j, ∑ k, (⟪f j,e i⟫_ℝ * ⟪e i,f k⟫_ℝ) *
      Q.associatedHom ℝ (W (f j)) (W (f k)) := by
    have eq := congrArg W (f.sum_repr' (e i))
    simp only [map_sum,map_smul] at eq
    conv_lhs => rw [← eq,expandQ]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [real_inner_comm (e i) (f k)]
  simp_rw [ex]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp_rw [← sum_mul,e.sum_inner_mul_inner,f.inner_eq_ite]
  simp [QuadraticMap.associated_eq_self_apply]

theorem spectral_negative (F G : V →ₗ[ℝ] X) (Q : QuadraticForm ℝ V)
    (freq : ∀ (a b : ℝ), a^2+b^2=1 → ∀ x y : V, F x = a • G x - b • G y →
      F y = b • G x + a • G y → (x ≠ 0 ∨ y ≠ 0) → Q x + Q y < 0)
    (w : Fin n → V) (hw : ∃ i, w i ≠ 0)
    (T : Col n ≃ₗᵢ[ℝ] Col n) (W : Col n →ₗ[ℝ] V)
    (hW : ∀ i, W (EuclideanSpace.basisFun (Fin n) ℝ i) = w i)
    (inter : ∀ z, F (W z) = G (W (T z))) :
    ∑ i, Q (w i) < 0 := by
  obtain ⟨e,v,a,b,h⟩ := rotations T n (by simp [Col])
  have neg (i) (hi : W (e i) ≠ 0 ∨ W (v i) ≠ 0) : Q (W (e i)) + Q (W (v i)) < 0 := by
    obtain ⟨hab,te,tv⟩ := h i
    exact freq _ _ hab _ _ (by rw [inter,te,map_sub,map_smul,map_smul,map_sub,map_smul,map_smul])
      (by rw [inter,tv,map_add,map_smul,map_smul,map_add,map_smul,map_smul]) hi
  have nz : ∃ i, W (e i) ≠ 0 := by
    by_contra! he
    obtain ⟨j,hj⟩ := hw
    apply hj
    rw [← hW]
    have t := congrArg W (e.sum_repr' (EuclideanSpace.basisFun (Fin n) ℝ j))
    simpa [map_sum,he] using t.symm
  obtain ⟨i,hi⟩ := nz
  have s : ∑ j, (Q (W (e j)) + Q (W (v j))) < 0 := by
    apply sum_neg' _ ⟨i,mem_univ i,neg i (.inl hi)⟩
    intro j _
    by_cases hn : W (e j) ≠ 0 ∨ W (v j) ≠ 0
    · exact (neg j hn).le
    push Not at hn
    simp [hn.1,hn.2]
  rw [sum_add_distrib,trace_change Q W e (EuclideanSpace.basisFun _ ℝ),
    trace_change Q W v (EuclideanSpace.basisFun _ ℝ)] at s
  simp_rw [hW] at s
  linarith

theorem balanced_negative [FiniteDimensional ℝ X] (F G : V →ₗ[ℝ] X) (Q : QuadraticForm ℝ V)
    (freq : ∀ (a b : ℝ), a^2+b^2=1 → ∀ x y : V, F x = a • G x - b • G y →
      F y = b • G x + a • G y → (x ≠ 0 ∨ y ≠ 0) → Q x + Q y < 0)
    (w : Fin n → V) (hw : ∃ i, w i ≠ 0)
    (bal : ∀ i j, let c := (Module.finBasis ℝ X).coord
                  ∑ k, c i (F (w k)) * c j (F (w k)) =
                  ∑ k, c i (G (w k)) * c j (G (w k))) :
    ∑ i, Q (w i) < 0 := by
  let c := (Module.finBasis ℝ X).coord
  let row := fun (D : V →ₗ[ℝ] X) i => (WithLp.toLp 2 (fun k => c i (D (w k))) : Col n)
  have gram (i j) : ⟪row F i,row F j⟫_ℝ = ⟪row G i,row G j⟫_ℝ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,row,c] using bal j i
  obtain ⟨T,hT⟩ := match_gram _ _ gram
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let W := e.toBasis.constr ℝ w
  have hW (i) : W (e i) = w i := by simp [W]
  have eval (D : V →ₗ[ℝ] X) (i) (z : Col n) : c i (D (W z)) = ⟪row D i,z⟫_ℝ := by
    have h := congrArg (fun x => c i (D (W x))) (e.sum_repr z)
    simp only [map_sum,map_smul,smul_eq_mul,hW] at h
    rw [← h]
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,row,e]
  apply spectral_negative F G Q freq w hw T W hW
  intro z
  apply (Module.finBasis ℝ X).ext_elem
  intro i
  change c i _ = c i _
  rw [eval,eval,← hT,T.inner_map_map]
end Part3

/-! ## Strict KYP by separation -/
section Part4
open Finset
variable {X U V : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V]

/-- Graph form, allowing unit-circle eigenvalues if nonzero autonomous
phasors are also tested. -/
theorem graph_converse [FiniteDimensional ℝ V] [FiniteDimensional ℝ X]
    (F G : V →ₗ[ℝ] X) (Q : QuadraticForm ℝ V)
    (freq : ∀ (a b : ℝ), a^2+b^2=1 → ∀ x y : V, F x = a • G x - b • G y →
      F y = b • G x + a • G y → (x ≠ 0 ∨ y ≠ 0) → Q x + Q y < 0) :
    ∃ P : QuadraticForm ℝ X, ∀ z : V, z ≠ 0 → Q z + P (F z) - P (G z) < 0 := by
  let c := (Module.finBasis ℝ X).coord
  let L := fun ij : Fin (Module.finrank ℝ X) × Fin (Module.finrank ℝ X) =>
    QuadraticMap.linMulLin (c ij.1) (c ij.2)
  let R := fun ij => (L ij).comp F - (L ij).comp G
  have dual (n : ℕ) (w : Fin n → V) (hw : ∃ i, w i ≠ 0)
      (bal : ∀ j, ∑ i, R j (w i) = 0) : ∑ i, Q (w i) < 0 := by
    apply balanced_negative F G Q freq w hw
    intro i j
    have h := bal (i,j)
    change ∑ k, (c i (F (w k)) * c j (F (w k)) - c i (G (w k)) * c j (G (w k))) = 0 at h
    rw [sum_sub_distrib,sub_eq_zero] at h
    exact h
  obtain ⟨d,hd⟩ := alternative R Q dual
  refine ⟨∑ i, d i • L i,fun z hz => ?_⟩
  have h := hd z hz
  simp only [R,sub_apply,QuadraticMap.comp_apply,mul_sub,sum_sub_distrib] at h
  simp only [sum_apply,smul_apply,smul_eq_mul]
  linarith only [h]

variable (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (Q : QuadraticForm ℝ (X × U))
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ U]

theorem fdi_implies_lmi (reg : Regular A) (h : StrictFDI A B Q) : StrictLMI A B Q := by
  have freq : ∀ (a b : ℝ), a^2+b^2=1 → ∀ x y : X × U,
      A.coprod B x = a • x.1 - b • y.1 →
      A.coprod B y = b • x.1 + a • y.1 →
      (x ≠ 0 ∨ y ≠ 0) → Q x + Q y < 0 := by
    rintro a b hab ⟨x,u⟩ ⟨y,v⟩ hx hy hn
    apply h a b hab x y u v hx hy
    by_contra! hu
    obtain ⟨rfl,rfl⟩ := hu
    simp [LinearMap.coprod_apply] at hx hy
    obtain ⟨rfl,rfl⟩ := reg a b hab x y hx hy
    exact hn.elim (· rfl) (· rfl)
  obtain ⟨P,hP⟩ := graph_converse (A.coprod B) (LinearMap.fst ℝ X U) Q freq
  exact ⟨P,fun x u => hP (x,u)⟩

/-- Strict discrete-time KYP. No controllability or Schur hypothesis. -/
theorem strict_kyp : StrictKYP A B Q :=
  fun reg => ⟨fdi_implies_lmi A B Q reg,lmi_implies_fdi A B Q⟩
end Part4

/-! ## Compactness in homogeneous coordinates -/
section Part5
/-- Compactify a family of approximate certificates in homogeneous
coordinates. The last hypothesis rules out certificates at infinity. -/
theorem close_certificates {W I : Type} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (t : W →ₗ[ℝ] ℝ) (L : I → W →ₗ[ℝ] ℝ) (D : I → ℝ)
    (hd : ∀ i, 0 ≤ D i)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ w, t w = 1 ∧ ∀ i, L i w ≤ D i * ε)
    (noEscape : ∀ w, t w = 0 → (∀ i, L i w ≤ 0) → w = 0) :
    ∃ w, t w = 1 ∧ ∀ i, L i w ≤ 0 := by
  let E := Fin (Module.finrank ℝ W) → ℝ
  let e : E ≃ₗ[ℝ] W := (Module.finBasis ℝ W).equivFun.symm
  let J := {r : ℝ // 0 < r}
  let : Nonempty J := ⟨⟨1,one_pos⟩⟩
  let S := fun r : J => Metric.sphere (0 : E) 1 ∩
    ({x | 0 ≤ t (e x)} ∩ ⋂ i, {x | L i (e x) ≤ t (e x) * D i * r.val})
  have closed (r : J) : IsClosed ({x | 0 ≤ t (e x)} ∩
      ⋂ i, {x | L i (e x) ≤ t (e x) * D i * r.val}) := by
    have ct : Continuous (fun x => t (e x)) := (t.comp e.toLinearMap).continuous_of_finiteDimensional
    refine (isClosed_le continuous_const ct).inter (isClosed_iInter fun i => ?_)
    exact isClosed_le ((L i).comp e.toLinearMap).continuous_of_finiteDimensional
      ((ct.mul continuous_const).mul continuous_const)
  have mono (r s : J) (h : r.val ≤ s.val) : S r ⊆ S s := by
    rintro x ⟨hx,ht,hi⟩
    refine ⟨hx,ht,Set.mem_iInter.mpr fun i => ?_⟩
    exact le_trans (Set.mem_iInter.mp hi i) (mul_le_mul_of_nonneg_left h (mul_nonneg ht (hd i)))
  have dir : Directed (· ⊇ ·) S := by
    intro r s
    rcases le_total r.val s.val with h|h
    · exact ⟨r,Set.Subset.rfl,mono r s h⟩
    · exact ⟨s,mono s r h,Set.Subset.rfl⟩
  have ne (r : J) : (S r).Nonempty := by
    obtain ⟨w,ht,hl⟩ := approx r.val r.property
    have hw : w ≠ 0 := by intro h; simp [h] at ht
    let a := ‖e.symm w‖⁻¹
    have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr fun h => hw (e.symm.injective
      (h.trans (map_zero e.symm).symm)))
    refine ⟨a • e.symm w,?_,?_,Set.mem_iInter.mpr fun i => ?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      exact inv_mul_cancel₀ (inv_pos.mp ha).ne'
    · change 0 ≤ t (e _)
      simpa [ht] using (show 0 ≤ a * t w by rw [ht,mul_one];exact ha.le)
    · change L i (e (a • e.symm w)) ≤ t (e (a • e.symm w)) * D i * r.val
      simp only [map_smul,e.apply_symm_apply,smul_eq_mul,ht,mul_one,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl i) ha.le
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S dir ne
    (fun r => (isCompact_sphere _ _).inter_right (closed r))
    (fun r => (isCompact_sphere _ _).isClosed.inter (closed r))
  have mem := Set.mem_iInter.mp hx
  obtain ⟨hn,ht,_⟩ := mem ⟨1,one_pos⟩
  have hl (i) : L i (e x) ≤ 0 := by
    by_contra! h
    obtain ⟨r,hr,hu⟩ := exists_pos_mul_lt h (t (e x) * D i)
    exact hu.not_ge (Set.mem_iInter.mp (mem ⟨r,hr⟩).2.2 i)
  have hp : 0 < t (e x) := by
    refine lt_of_le_of_ne ht ?_
    intro he
    have h := e.injective ((noEscape _ he.symm hl).trans (map_zero e).symm)
    simp [h] at hn
  refine ⟨(t (e x))⁻¹ • e x,?_,fun i => ?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hp.ne']
  rw [map_smul,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (hl i)
end Part5

/-! ## Controllability and non-strict KYP -/
section Part6
open Finset

variable {X U : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
  (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (Q : QuadraticForm ℝ (X × U))

/-- State after n steps with initial state x and inputs u 0, ..., u (n-1). -/
def state (x : X) (u : ℕ → U) : ℕ → X
  | 0 => x
  | n+1 => A (state x u n) + B (u n)

/-- Every target is reachable from zero at one common finite horizon. -/
def Controllable : Prop := ∃ n : ℕ, ∀ y : X, ∃ u : ℕ → U, state A B 0 u n = y

/-- A nonincreasing quadratic form for all inputs vanishes by reachability
from zero and steering back to zero at the same horizon. -/
theorem no_recession (ctrl : Controllable A B) (P : QuadraticForm ℝ X)
    (dec : ∀ x u, P (A x + B u) ≤ P x) : P = 0 := by
  obtain ⟨n,hn⟩ := ctrl
  have bound (x : X) (u : ℕ → U) (k : ℕ) : P (state A B x u k) ≤ P x := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (dec _ _).trans ih
  have split (x : X) (u : ℕ → U) (k : ℕ) :
      state A B x u k = state A B x 0 k + state A B 0 u k := by
    induction k with
    | zero => simp [state]
    | succ k ih => simp only [state,ih,map_add,Pi.zero_apply,map_zero,add_zero,add_assoc]
  apply QuadraticMap.ext
  intro x
  obtain ⟨u,hu⟩ := hn x
  obtain ⟨v,hv⟩ := hn (-state A B x 0 n)
  have h1 := bound 0 u n
  have h2 := bound x v n
  rw [hu,map_zero] at h1
  rw [split x v n,hv,add_neg_cancel,map_zero] at h2
  exact le_antisymm h1 h2

def WeakFDI : Prop :=
  ∀ a b : ℝ, a^2 + b^2 = 1 → ∀ (x y : X) (u v : U),
    A x + B u = a • x - b • y → A y + B v = b • x + a • y →
    Q (x,u) + Q (y,v) ≤ 0

def WeakLMI : Prop :=
  ∃ P : QuadraticForm ℝ X, ∀ (x : X) (u : U),
    Q (x,u) + P (A x + B u) - P x ≤ 0

theorem weak_forward (h : WeakLMI A B Q) : WeakFDI A B Q := by
  obtain ⟨P,hP⟩ := h
  intro a b hab x y u v hx hy
  have l := add_le_add (hP x u) (hP y v)
  rw [hx,hy] at l
  linarith only [l,rotation P x y a b hab]

theorem pd_form (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    ∃ D : QuadraticForm ℝ V, ∀ x, x ≠ 0 → 0 < D x := by
  let b := Module.finBasis ℝ V
  refine ⟨∑ i, QuadraticMap.linMulLin (b.coord i) (b.coord i),fun x hx => ?_⟩
  have h : ∃ i, b.coord i x ≠ 0 := by
    by_contra! he
    apply hx
    apply b.ext_elem
    intro i
    rw [map_zero]
    exact he i
  obtain ⟨i,hi⟩ := h
  rw [sum_apply]
  exact sum_pos' (fun j _ => mul_self_nonneg (b.coord j x))
    ⟨i,mem_univ i,mul_self_pos.mpr hi⟩

theorem forms_finite [FiniteDimensional ℝ X] : FiniteDimensional ℝ (QuadraticForm ℝ X) := by
  apply Module.Finite.of_injective
    (QuadraticMap.associatedHom ℝ : QuadraticForm ℝ X →ₗ[ℝ] LinearMap.BilinForm ℝ X)
  intro P R h
  apply QuadraticMap.ext
  intro x
  rw [← QuadraticMap.associated_eq_self_apply ℝ P x,h,QuadraticMap.associated_eq_self_apply]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ U]

/-- Non-strict KYP under controllability. No condition on the sign of P. -/
theorem nonstrict_kyp (reg : Regular A) (ctrl : Controllable A B) :
    WeakFDI A B Q ↔ WeakLMI A B Q := by
  refine ⟨fun h => ?_,weak_forward A B Q⟩
  obtain ⟨D,hd⟩ := pd_form (X × U)
  have dn (z) : 0 ≤ D z := by
    by_cases hz : z = 0
    · simp [hz]
    exact (hd z hz).le
  let W := ℝ × QuadraticForm ℝ X
  have : FiniteDimensional ℝ (QuadraticForm ℝ X) := forms_finite
  let t := LinearMap.fst ℝ ℝ (QuadraticForm ℝ X)
  let L : X × U → (ℝ × QuadraticForm ℝ X) →ₗ[ℝ] ℝ := fun z =>
    { toFun := fun w => w.1 * Q z + w.2 (A z.1 + B z.2) - w.2 z.1
      map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_apply];ring
      map_smul' := by intro r x; simp only [Prod.smul_fst,Prod.smul_snd,smul_apply,
                        smul_eq_mul,RingHom.id_apply];ring }
  have approx (ε : ℝ) (hε : 0 < ε) : ∃ w : W, t w = 1 ∧ ∀ i, L i w ≤ D i * ε := by
    have f : StrictFDI A B (Q - ε • D) := by
      intro a b hab x y u v hx hy hn
      simp only [sub_apply,smul_apply,smul_eq_mul]
      have pos : 0 < D (x,u) + D (y,v) := by
        rcases hn with hu|hv
        · exact add_pos_of_pos_of_nonneg (hd _ (fun e => hu (congrArg Prod.snd e))) (dn _)
        exact add_pos_of_nonneg_of_pos (dn _) (hd _ (fun e => hv (congrArg Prod.snd e)))
      linarith only [h a b hab x y u v hx hy,mul_pos hε pos]
    obtain ⟨P,hP⟩ := fdi_implies_lmi A B _ reg f
    refine ⟨(1,P),rfl,?_⟩
    rintro ⟨x,u⟩
    change 1 * Q (x,u) + P (A x + B u) - P x ≤ D (x,u) * ε
    by_cases hz : (x,u) = (0 : X × U)
    · have h1 : x = 0 := congrArg Prod.fst hz
      have h2 : u = 0 := congrArg Prod.snd hz
      rw [hz,h1,h2];simp
    have l := hP x u hz
    simp only [sub_apply,smul_apply,smul_eq_mul] at l
    linarith
  have esc (w : W) (ht : t w = 0) (hl : ∀ i, L i w ≤ 0) : w = 0 := by
    refine Prod.ext ht (no_recession A B ctrl w.2 ?_)
    intro x u
    have l : w.1 * Q (x,u) + w.2 (A x + B u) - w.2 x ≤ 0 := hl (x,u)
    change w.1 = 0 at ht
    simpa [ht,sub_nonpos] using l
  obtain ⟨w,ht,hl⟩ := close_certificates t L D dn approx esc
  refine ⟨w.2,fun x u => ?_⟩
  have l : w.1 * Q (x,u) + w.2 (A x + B u) - w.2 x ≤ 0 := hl (x,u)
  change w.1 = 1 at ht
  simpa [ht] using l
end Part6

/-! ## Equivalence with the real block resolvent -/
section Part7
variable {X U : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
  (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (Q : QuadraticForm ℝ (X × U))

/-- The real block matrix of (a+ib)I-A. -/
def pencil (a b : ℝ) : X × X →ₗ[ℝ] X × X :=
  ((a • LinearMap.id - A).coprod ((-b) • LinearMap.id)).prod
    ((b • LinearMap.id).coprod (a • LinearMap.id - A))

theorem pencil_eq (a b : ℝ) (x y : X) :
    pencil A a b (x,y) = (a • x - b • y - A x, b • x + a • y - A y) := by
  simp [pencil,LinearMap.coprod_apply]
  abel_nf
  trivial

variable [FiniteDimensional ℝ X]

theorem pencil_bijective (reg : Regular A) (a b : ℝ) (hab : a^2+b^2=1) :
    Function.Bijective (pencil A a b) := by
  suffices h : Function.Injective (pencil A a b) from
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨x,y⟩ h
  rw [pencil_eq] at h
  have h1 : a • x - b • y - A x = 0 := congrArg Prod.fst h
  have h2 : b • x + a • y - A y = 0 := congrArg Prod.snd h
  obtain ⟨rfl,rfl⟩ := reg a b hab x y (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm
  rfl

/-- Real and imaginary parts of ((a+ib)I-A)⁻¹ B (u+iv). -/
def response (reg : Regular A) (a b : ℝ) (hab : a^2+b^2=1) (u v : U) : X × X :=
  (LinearEquiv.ofBijective _ (pencil_bijective A reg a b hab)).symm (B u,B v)

theorem response_iff (reg : Regular A) (a b : ℝ) (hab : a^2+b^2=1)
    (u v : U) (x y : X) :
    response A B reg a b hab u v = (x,y) ↔
    A x + B u = a • x - b • y ∧ A y + B v = b • x + a • y := by
  unfold response
  rw [LinearEquiv.symm_apply_eq]
  change (B u,B v) = pencil A a b (x,y) ↔ _
  rw [pencil_eq,Prod.mk.injEq]
  apply and_congr <;> rw [eq_sub_iff_add_eq,add_comm]

variable [FiniteDimensional ℝ U]

theorem strict_resolvent_kyp (reg : Regular A) :
    (∀ (a b : ℝ) (hab : a^2+b^2=1) (u v : U), (u ≠ 0 ∨ v ≠ 0) →
      let z := response A B reg a b hab u v
      Q (z.1,u) + Q (z.2,v) < 0) ↔ StrictLMI A B Q := by
  rw [← strict_kyp A B Q reg]
  constructor
  · intro h a b hab x y u v hx hy hn
    have t := h a b hab u v hn
    rw [(response_iff A B reg a b hab u v x y).mpr ⟨hx,hy⟩] at t
    exact t
  intro h a b hab u v hn
  let z := response A B reg a b hab u v
  obtain ⟨hx,hy⟩ := (response_iff A B reg a b hab u v z.1 z.2).mp rfl
  exact h a b hab _ _ _ _ hx hy hn

theorem nonstrict_resolvent_kyp (reg : Regular A) (ctrl : Controllable A B) :
    (∀ (a b : ℝ) (hab : a^2+b^2=1) (u v : U),
      let z := response A B reg a b hab u v
      Q (z.1,u) + Q (z.2,v) ≤ 0) ↔ WeakLMI A B Q := by
  rw [← nonstrict_kyp A B Q reg ctrl]
  constructor
  · intro h a b hab x y u v hx hy
    have t := h a b hab u v
    rw [(response_iff A B reg a b hab u v x y).mpr ⟨hx,hy⟩] at t
    exact t
  intro h a b hab u v
  let z := response A B reg a b hab u v
  obtain ⟨hx,hy⟩ := (response_iff A B reg a b hab u v z.1 z.2).mp rfl
  exact h a b hab _ _ _ _ hx hy
end Part7

end DiscreteIQC.KYP
