import Polygon
noncomputable section
namespace Multi.Explicit
open DiscreteIQC.OZF Finset
variable {n : ℕ}
def lower (v z : Vec (n+1)) := univ.sup' univ_nonempty (fun i => min (v i) (z i))
def upper (v z : Vec (n+1)) := univ.inf' univ_nonempty (fun i => max (v i) (z i))
def mid (v z : Vec (n+1)) := (lower v z + upper v z)/2
def roots (x : Vec (n+1)) (d : ℝ) : Vec (n+1) := fun i => -x i / d
def moved (v : Vec (n+1)) (c : ℝ) := v - c • (1 : Vec (n+1))
def Common (v x : Vec (n+1)) := ∀ i j, v i ≤ v j ∧ x i ≤ x j ∨ v j ≤ v i ∧ x j ≤ x i

theorem interval {v x : Vec (n+1)} {d : ℝ} (hd : 0 < d) (o : Common v x) :
    lower v (roots x d) ≤ upper v (roots x d) := by
  apply sup'_le
  intro i _
  apply le_inf'
  intro j _
  rcases o i j with h|h
  · exact (min_le_left _ _).trans (h.1.trans (le_max_left _ _))
  exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right (neg_le_neg h.2)
    hd.le).trans (le_max_right _ _))

theorem midpoint {v x : Vec (n+1)} {d : ℝ} (hd : 0 < d) (o : Common v x) :
    mid v (roots x d) ∈ Set.Icc (lower v (roots x d)) (upper v (roots x d)) := by
  have h := interval hd o
  unfold mid
  constructor <;> linarith

theorem between_iff (v z c : ℝ) :
    min v z ≤ c ∧ c ≤ max v z ↔ 0 ≤ (v-c)*(c-z) := by
  rw [mul_nonneg_iff]
  simp only [sub_nonneg,sub_nonpos]
  rcases le_total v z with h|h
  · rw [min_eq_left h,max_eq_right h]
    constructor
    · exact fun b => Or.inr ⟨b.1,b.2⟩
    rintro (⟨p,q⟩|⟨p,q⟩) <;> constructor <;> linarith
  rw [min_eq_right h,max_eq_left h]
  constructor
  · exact fun b => Or.inl ⟨b.2,b.1⟩
  rintro (⟨p,q⟩|⟨p,q⟩) <;> constructor <;> linarith

theorem exact_interval (v x : Vec (n+1)) {d : ℝ} (hd : 0 < d) (c : ℝ) :
    c ∈ Set.Icc (lower v (roots x d)) (upper v (roots x d)) ↔
    ∀ i, 0 ≤ (v i-c)*(x i+d*c) := by
  have eq (i) : (v i-c)*(x i+d*c) = ((v i-c)*(c-roots x d i))*d := by
    have e : roots x d i * d = -x i := div_mul_cancel₀ _ hd.ne'
    rw [mul_assoc,sub_mul c _ d,e];ring
  simp only [eq,mul_nonneg_iff_of_pos_right hd,← between_iff]
  constructor
  · intro m i
    exact ⟨(le_sup' (fun j => min (v j) (roots x d j)) (mem_univ i)).trans m.1,
      m.2.trans (inf'_le (fun j => max (v j) (roots x d j)) (mem_univ i))⟩
  intro h
  exact ⟨sup'_le _ _ (fun i _ => (h i).1),le_inf' _ _ (fun i _ => (h i).2)⟩

variable {C : Vec (n+1) →ₗ[ℝ] Vec (n+1)} {g a : ℝ} {v : Vec (n+1)}

theorem moved_at (v : Vec (n+1)) (c : ℝ) (i) : moved v c i = v i-c := by simp [moved]

theorem input_at (hg : dc C g) (v : Vec (n+1)) (c : ℝ) (i) :
    C (moved v c) i = C v i - g*c := by
  unfold dc at hg
  simp [moved,hg,mul_comm]

theorem graph_iff_interval (hg : dc C g) (ha : 0 < a) (l : g < a)
    (o : Common v (residual C a v)) (c : ℝ) :
    K (a • moved v c) (C (moved v c) - a • moved v c) ↔
    c ∈ Set.Icc (lower v (roots (residual C a v) (a-g)))
      (upper v (roots (residual C a v) (a-g))) := by
  rw [exact_interval _ _ (sub_pos.mpr l)]
  have ex (i) : (C (moved v c) - a • moved v c) i = residual C a v i + (a-g)*c := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,input_at hg,moved_at,res];ring
  have eq (i) : (a • moved v c) i * (C (moved v c) - a • moved v c) i =
      a*((v i-c)*(residual C a v i+(a-g)*c)) := by
    rw [ex,Pi.smul_apply,smul_eq_mul,moved_at,mul_assoc]
  constructor
  · intro h i
    have d := h i.succ 0
    simp only [anchor_zero,anchor_succ,sub_zero,eq,mul_nonneg_iff_of_pos_left ha] at d
    exact d
  intro h
  have d (i) : 0 ≤ (a • moved v c) i * (C (moved v c) - a • moved v c) i := by
    rw [eq];exact mul_nonneg ha.le (h i)
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp
  · simp only [anchor_zero,anchor_succ,zero_sub,neg_mul_neg];apply d
  · simp only [anchor_zero,anchor_succ,sub_zero];apply d
  rename_i i j
  simp only [anchor_succ,ex,Pi.smul_apply,smul_eq_mul,moved_at]
  rcases o i j with e|e
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
      (by linarith [e.1]) ha.le)) (by linarith [e.2])
  exact mul_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (by linarith [e.1]) ha.le)) (by linarith [e.2])
end Multi.Explicit
