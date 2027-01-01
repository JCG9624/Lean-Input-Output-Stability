import InputOutput.DiscreteTime.IOConverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elimination of scalar feedthrough in positive feedback.
The strictly proper part has impulse response h. The full plant is h * y + D y.
The signal proofs use the existing DiscreteIQC energy, convolution and causal inverse.
No stability or rationality assumption on h is needed for this reduction. -/
noncomputable section
namespace DiscreteIQC.DirectTerm
open DiscreteIQC.IO OZF
set_option maxHeartbeats 800000

def ClassK (k : ℝ) (φ : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ ∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ k * (b-a)

def shift (D : ℝ) (φ : ℝ → ℝ) (v : ℝ) := v - D * φ v
def newK (k D : ℝ) := k / (1 - k*D)

variable {k D : ℝ} {φ ψ : ℝ → ℝ}

theorem slope_iff (hk : 0 < k) :
    ClassK k φ ↔ Slope (fun s => φ s / k) := by
  constructor
  · rintro ⟨hz,h⟩
    refine ⟨by simp [hz], fun a b hab => div_le_div_of_nonneg_right
      (sub_nonneg.mp (h a b hab).1) hk.le, ?_⟩
    intro a b hab
    change a - φ a / k ≤ b - φ b / k
    have h' : (φ b - φ a)/k ≤ b-a := (div_le_iff₀ hk).mpr (by
      rw [mul_comm]; exact (h a b hab).2)
    rw [sub_div] at h'
    linarith
  · rintro ⟨hz,hm,hr⟩
    refine ⟨(div_eq_zero_iff.mp hz).resolve_right hk.ne', ?_⟩
    intro a b hab
    have m : φ a/k ≤ φ b/k := hm hab
    have r : a - φ a/k ≤ b - φ b/k := hr hab
    rw [mul_comm k]
    exact ⟨sub_nonneg.mpr ((div_le_div_iff_of_pos_right hk).mp m),
      (div_le_iff₀ hk).mp (by rw [sub_div]; linarith)⟩

theorem shift_lower (hf : ClassK k φ) {a b : ℝ} (hab : a ≤ b) :
    min 1 (1-k*D) * (b-a) ≤ shift D φ b - shift D φ a := by
  obtain ⟨hm,hu⟩ := hf.2 a b hab
  unfold shift
  rcases le_total 0 D with hd|hd
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hab))
    linarith [mul_le_mul_of_nonneg_left hu hd]
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hab))
    linarith [mul_nonpos_of_nonpos_of_nonneg hd hm]

theorem shift_strict (hd : 0 < 1-k*D) (hf : ClassK k φ) :
    StrictMono (shift D φ) := by
  intro a b hab
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (lt_min one_pos hd) (sub_pos.mpr hab))
    (shift_lower hf hab.le))

theorem shift_bijective (hk : 0 < k) (hd : 0 < 1-k*D) (hf : ClassK k φ) :
    Function.Bijective (shift D φ) := by
  refine ⟨(shift_strict hd hf).injective, ?_⟩
  have hc : Continuous φ := by
    apply LipschitzWith.continuous (K := ⟨k,hk.le⟩)
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (φ a) (φ b) ≤ k * dist a b
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total a b with hab|hab
    · rw [abs_sub_comm, abs_of_nonneg (hf.2 a b hab).1, abs_sub_comm a b,
        abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (hf.2 a b hab).2
    · rw [abs_of_nonneg (hf.2 b a hab).1, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact (hf.2 b a hab).2
  have cont : Continuous (shift D φ) := continuous_id.sub (continuous_const.mul hc)
  intro w
  let c := min 1 (1-k*D)
  have cp : 0 < c := lt_min one_pos hd
  let r := |w| / c
  have rp : 0 ≤ r := div_nonneg (abs_nonneg _) cp.le
  have eq : c*r = |w| := mul_div_cancel₀ _ cp.ne'
  have z : shift D φ 0 = 0 := by simp [shift,hf.1]
  have l : c*(0 - -r) ≤ shift D φ 0 - shift D φ (-r) :=
    shift_lower hf (neg_nonpos.mpr rp)
  have u : c*(r-0) ≤ shift D φ r - shift D φ 0 := shift_lower hf rp
  have mem : w ∈ Set.Icc (shift D φ (-r)) (shift D φ r) :=
    ⟨by linarith [neg_le_abs w], by linarith [le_abs_self w]⟩
  obtain ⟨v,_,hv⟩ := intermediate_value_Icc (neg_le_self rp) cont.continuousOn mem
  exact ⟨v,hv⟩

def changeVar (hk : 0 < k) (hd : 0 < 1-k*D) (hf : ClassK k φ) : ℝ ≃ ℝ :=
  Equiv.ofBijective _ (shift_bijective hk hd hf)

def transform (hk : 0 < k) (hd : 0 < 1-k*D) (hf : ClassK k φ) : ℝ → ℝ :=
  φ ∘ (changeVar hk hd hf).symm

theorem on_graph (hk : 0 < k) (hd : 0 < 1-k*D) (hf : ClassK k φ) (v : ℝ) :
    transform hk hd hf (shift D φ v) = φ v :=
  congrArg φ ((changeVar hk hd hf).symm_apply_apply v)

theorem transformed_class (hk : 0 < k) (hd : 0 < 1-k*D) (hf : ClassK k φ) :
    ClassK (newK k D) (transform hk hd hf) := by
  constructor
  · simpa [shift,hf.1] using on_graph hk hd hf 0
  intro a b hab
  obtain ⟨u,rfl⟩ := (shift_bijective hk hd hf).2 a
  obtain ⟨v,rfl⟩ := (shift_bijective hk hd hf).2 b
  rw [on_graph,on_graph]
  obtain ⟨hm,hu⟩ := hf.2 u v ((shift_strict hd hf).le_iff_le.mp hab)
  refine ⟨hm, ?_⟩
  rw [newK,div_mul_eq_mul_div,le_div_iff₀ hd]
  unfold shift
  linarith


theorem reciprocal (hk : 0 < k) (hd : 0 < 1-k*D) :
    1 / newK k D = 1/k - D := by
  unfold newK
  field_simp

theorem graph_invariant (hk : 0 < k) (hd : 0 < 1-k*D) (v y : ℝ) :
    (v - D*y) - (1/newK k D)*y = v - (1/k)*y := by
  rw [reciprocal hk hd]; ring

theorem reverse_margin (hd : 0 < 1-k*D) : 0 < 1-newK k D*(-D) := by
  have e : 1-newK k D*(-D) = 1/(1-k*D) := by
    unfold newK
    field_simp
    ring
  rw [e]; exact div_pos one_pos hd

theorem reverse_bound (hd : 0 < 1-k*D) : newK (newK k D) (-D) = k := by
  have hr := reverse_margin hd
  unfold newK at *
  field_simp
  ring

/-- The inverse is the same construction with feedthrough -D. -/
theorem inverse_transform (hk : 0 < k) (hd : 0 < 1-k*D) (hf : ClassK k φ) :
    transform (div_pos hk hd) (reverse_margin hd) (transformed_class hk hd hf) = φ := by
  funext v
  have h := on_graph (div_pos hk hd) (reverse_margin hd)
    (transformed_class hk hd hf) (shift D φ v)
  have e : shift (-D) (transform hk hd hf) (shift D φ v) = v := by
    rw [shift,on_graph,shift]; ring
  rwa [e,on_graph] at h

def classEquiv (hk : 0 < k) (hd : 0 < 1-k*D) :
    {φ // ClassK k φ} ≃ {ψ // ClassK (newK k D) ψ} where
  toFun f := ⟨transform hk hd f.property, transformed_class hk hd f.property⟩
  invFun g := ⟨transform (div_pos hk hd) (reverse_margin hd) g.property, by
    have h := transformed_class (show 0 < newK k D from div_pos hk hd) (reverse_margin hd) g.property
    rw [reverse_bound hd] at h
    exact h⟩
  left_inv f := Subtype.ext (inverse_transform hk hd f.property)
  right_inv g := by
    apply Subtype.ext
    funext w
    let f := transform (div_pos hk hd) (reverse_margin hd) g.property
    have hf : ClassK k f := by
      have h := transformed_class (show 0 < newK k D from div_pos hk hd) (reverse_margin hd) g.property
      rwa [reverse_bound hd] at h
    change transform hk hd hf w = g.val w
    have hm : f (shift (-D) g.val w) = g.val w :=
      on_graph (div_pos hk hd) (reverse_margin hd) g.property w
    have e : shift D f (shift (-D) g.val w) = w := by
      rw [shift,hm,shift]; ring
    exact (congrArg (transform hk hd hf) e.symm).trans
      ((on_graph hk hd hf _).trans hm)

/-- The margin is sharp for simultaneous scalar algebraic well-posedness. -/
theorem sharp (hk : 0 < k) :
    (∀ f, ClassK k f → Function.Bijective (shift D f)) ↔ 0 < 1-k*D := by
  refine ⟨fun h => ?_, fun hd _ hf => shift_bijective hk hd hf⟩
  by_contra! hbad
  have hp : 0 < D := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hk.le hn]
  have hf : ClassK k (fun v => v/D) := by
    refine ⟨zero_div D,fun a b hab => ?_⟩
    rw [← sub_div]
    refine ⟨div_nonneg (sub_nonneg.mpr hab) hp.le,(div_le_iff₀ hp).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_right (show 1 ≤ k*D by linarith) (sub_nonneg.mpr hab)]
  apply zero_ne_one (α := ℝ)
  apply (h _ hf).1
  simp [shift,hp.ne']

abbrev Sig := Signal ℝ

/-- The residual equals d exactly when v = d + H₀ y + D y and y = φ(v). -/
def equation (h : Sig) (D : ℝ) (φ : ℝ → ℝ) (v : Sig) : Sig :=
  fun t => shift D φ (v t) - conv h (memory φ v) t

theorem equation_iff (h v d : Sig) :
    equation h D φ v = d ↔
      ∀ t, v t = d t + conv h (memory φ v) t + D * φ (v t) := by
  constructor
  · intro e t
    have a := congrFun e t
    unfold equation shift at a
    linarith
  · intro e
    funext t
    unfold equation shift
    linarith [e t]

theorem conjugacy (h : Sig) (hk : 0 < k) (hd : 0 < 1-k*D) (hf : ClassK k φ)
    (v : Sig) :
    equation h D φ v =
      residual (conv h ∘ memory (transform hk hd hf)) 1 (shift D φ ∘ v) := by
  have eq : memory (transform hk hd hf) (shift D φ ∘ v) = memory φ v :=
    funext fun i => on_graph hk hd hf (v i)
  funext i
  simp only [residual, Function.comp_apply, eq, one_smul, equation]

/-- A two-sided causal inverse on ALL signals, including infinite-energy inputs. -/
def wellPosed (h : Sig) (h0 : h 0 = 0) (hk : 0 < k) (hd : 0 < 1-k*D)
    (hf : ClassK k φ) : WellPosed (equation h D φ) := by
  let e := changeVar hk hd hf
  let W := IO.wellposed h h0 (transform hk hd hf) 1
  refine ⟨fun d => e.symm ∘ W.solve d, ?_, ?_, ?_⟩
  · intro v
    rw [conjugacy h hk hd hf,W.left]
    exact funext fun i => e.symm_apply_apply (v i)
  · intro d
    rw [conjugacy h hk hd hf]
    have eq : shift D φ ∘ (e.symm ∘ W.solve d) = W.solve d :=
      funext fun i => e.apply_symm_apply (W.solve d i)
    rw [eq]
    exact W.right d
  · intro N d
    funext i
    have eq := congrFun (W.causal N d) i
    by_cases hi : i < N
    · simp only [cut,ite_eq_left hi] at eq
      simp only [cut,ite_eq_left hi,Function.comp_apply]
      exact congrArg e.symm eq
    · simp only [cut,ite_eq_right hi]

theorem unique (h : Sig) (h0 : h 0 = 0) (hk : 0 < k) (hd : 0 < 1-k*D)
    (hf : ClassK k φ) (d : Sig) : ∃! v, equation h D φ v = d := by
  let W := wellPosed h h0 hk hd hf
  refine ⟨W.solve d,W.right d,fun v hv => ?_⟩
  exact (W.left v).symm.trans (congrArg W.solve hv)

/-- The complete family of maps d ↦ y, each realised by one fixed scalar map. -/
def responses (h : Sig) (D k : ℝ) : Set (Sig → Sig) :=
  {T | ∃ f, ClassK k f ∧ ∀ d, ∃ v, equation h D f v = d ∧ T d = memory f v}

theorem matched (h : Sig) (hk : 0 < k) (hd : 0 < 1-k*D) (hf : ClassK k φ)
    (d y : Sig) :
    (∃ v, equation h D φ v = d ∧ y = memory φ v) ↔
    (∃ w, equation h 0 (transform hk hd hf) w = d ∧ y = memory (transform hk hd hf) w) := by
  have key (v : Sig) :
      equation h 0 (transform hk hd hf) (shift D φ ∘ v) = equation h D φ v ∧
      memory (transform hk hd hf) (shift D φ ∘ v) = memory φ v := by
    have he : memory (transform hk hd hf) (shift D φ ∘ v) = memory φ v :=
      funext fun t => on_graph hk hd hf (v t)
    refine ⟨?_,he⟩
    funext i
    simp only [equation,he,Function.comp_apply,shift,zero_mul,sub_zero]
  constructor
  · rintro ⟨v,hv,hy⟩
    exact ⟨shift D φ ∘ v,(key v).1.trans hv,hy.trans (key v).2.symm⟩
  · rintro ⟨w,hw,hy⟩
    let e := changeVar hk hd hf
    let v := e.symm ∘ w
    have hs : shift D φ ∘ v = w := funext fun t => e.apply_symm_apply (w t)
    have a := key v
    rw [hs] at a
    exact ⟨v,a.1.symm.trans hw,hy.trans a.2⟩

theorem same_responses (h : Sig) (hk : 0 < k) (hd : 0 < 1-k*D) :
    responses h D k = responses h 0 (newK k D) := by
  ext T
  constructor
  · rintro ⟨f,hf,ht⟩
    exact ⟨_,transformed_class hk hd hf,fun d => (matched h hk hd hf d _).mp (ht d)⟩
  · rintro ⟨g,hg,ht⟩
    obtain ⟨f,he⟩ := (classEquiv hk hd).surjective ⟨g,hg⟩
    have eq : transform hk hd f.property = g := congrArg Subtype.val he
    refine ⟨f.val,f.property,fun d => (matched h hk hd f.property d _).mpr ?_⟩
    rw [eq]
    exact ht d

def Absolute (h : Sig) (D k : ℝ) : Prop :=
  ∀ T ∈ responses h D k, ∀ d, FiniteEnergy (energy ℝ) d → FiniteEnergy (energy ℝ) (T d)

def gainBounds (h : Sig) (D k : ℝ) : Set ℝ :=
  {γ | 0 ≤ γ ∧ ∀ T ∈ responses h D k, GainSq T (γ^2)}

/-- Infimum in the extended nonnegative reals, so no finite bound gives +∞. -/
def worstGain (h : Sig) (D k : ℝ) : ENNReal :=
  sInf (ENNReal.ofReal '' gainBounds h D k)

theorem same_bounds (h : Sig) (hk : 0 < k) (hd : 0 < 1-k*D) :
    gainBounds h D k = gainBounds h 0 (newK k D) := by
  unfold gainBounds
  rw [same_responses h hk hd]

/-- Elimination of the direct term. Both loops have causal, two-sided inverses.
The common disturbance-output operators preserve qualitative stability and gain. -/
theorem elimination (h : Sig) (h0 : h 0 = 0) (hk : 0 < k) (hd : 0 < 1-k*D) :
    (∀ f, ClassK k f → Nonempty (WellPosed (equation h D f))) ∧
    (∀ g, ClassK (newK k D) g → Nonempty (WellPosed (equation h 0 g))) ∧
    (Absolute h D k ↔ Absolute h 0 (newK k D)) ∧
    worstGain h D k = worstGain h 0 (newK k D) := by
  refine ⟨fun _ hf => ⟨wellPosed h h0 hk hd hf⟩,
    fun _ hg => ⟨wellPosed h h0 (div_pos hk hd) (by simp) hg⟩, ?_, ?_⟩
  · unfold Absolute
    rw [same_responses h hk hd]
  · unfold worstGain
    rw [same_bounds h hk hd]


/-- A family member is precisely the actual response of the unique causal
solver for one admissible map. This also connects the relational statement
to the implementation of the feedback recursion. -/
theorem response_iff (h : Sig) (h0 : h 0 = 0) (hk : 0 < k) (hd : 0 < 1-k*D)
    (T : Sig → Sig) :
    T ∈ responses h D k ↔
      ∃ (f : ℝ → ℝ) (hf : ClassK k f), T = memory f ∘ (wellPosed h h0 hk hd hf).solve := by
  constructor
  · rintro ⟨f,hf,ht⟩
    refine ⟨f,hf,?_⟩
    funext d
    obtain ⟨v,hv,hy⟩ := ht d
    rw [hy,Function.comp_apply,← hv,(wellPosed h h0 hk hd hf).left]
  · rintro ⟨f,hf,rfl⟩
    let W := wellPosed h h0 hk hd hf
    exact ⟨f,hf,fun d => ⟨W.solve d,W.right d,rfl⟩⟩

end DiscreteIQC.DirectTerm
