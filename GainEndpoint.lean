import StabilityProofs.Proposition8
import StabilityProofs.Theorem6
noncomputable section
namespace DiscreteIQC.IO.Gap
open OZF Periodic Recovery Finset Filter
open scoped Topology
set_option maxHeartbeats 1200000
variable {h : Sig} {p : ℕ} {k l : ℝ}

lemma triangle_sq (u v : Vec p) :
    Real.sqrt (sq (u+v)) ≤ Real.sqrt (sq u) + Real.sqrt (sq v) := by
  have e : sq (u+v) = sq u + sq v + 2 * ∑ i, u i * v i := by
    simp only [sq,Pi.add_apply,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have c := sum_mul_sq_le_sq_mul_sq univ u v
  have a := Real.sq_sqrt (sq0 u)
  have b := Real.sq_sqrt (sq0 v)
  have m : (∑ i, u i * v i) ≤ Real.sqrt (sq u) * Real.sqrt (sq v) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,a,b]
    exact c
  rw [Real.sqrt_le_iff,e]
  exact ⟨by positivity,by nlinarith⟩

variable (hh : Summable fun j => ‖h j‖)
theorem residual_shift (p : ℕ) [NeZero p] (hk : 0 < k) (hl : 0 < l) :
    periodicResidual hh p k ≤ periodicResidual hh p l + |k⁻¹ - l⁻¹| := by
  have least (r : ℝ) (hr : 0 < r) : IsLeast (residuals hh p r) (periodicResidual hh p r) := by
    rw [periodicResidual,(res_min hh hr).csInf_eq]
    exact res_min hh hr
  obtain ⟨y,x,g,ey,w⟩ := (least l hl).1
  refine ((least k hk).2 (show Real.sqrt (sq (x + k⁻¹ • y - circ h hh p y)) ∈
    residuals hh p k from ⟨y,x,g,ey,rfl⟩)).trans ?_
  have t := triangle_sq (x + l⁻¹ • y - circ h hh p y) ((k⁻¹-l⁻¹) • y)
  rw [scale_sq,ey,mul_one,Real.sqrt_sq_eq_abs,w,sub_smul,
      show x + l⁻¹ • y - circ h hh p y + (k⁻¹ • y - l⁻¹ • y) =
          x + k⁻¹ • y - circ h hh p y by abel] at t
  exact t

variable (h0 : h 0 = 0)
include hh h0 in
theorem reciprocal_shift (hk : 0 < k) (hl : 0 < l) :
    reciprocal h k ≤ reciprocal h l + |k⁻¹ - l⁻¹| :=
  le_of_tendsto_of_tendsto (proposition8_limit hh hk h0)
    ((proposition8_limit hh hl h0).add_const _)
    (Eventually.of_forall fun n => residual_shift hh (n+1) hk hl)

include hh h0 in
theorem reciprocal_lipschitz (hk : 0 < k) (hl : 0 < l) :
    |reciprocal h k - reciprocal h l| ≤ |k⁻¹ - l⁻¹| := by
  have t := reciprocal_shift hh h0 hl hk
  rw [abs_sub_comm] at t
  rw [abs_le]
  constructor <;> linarith [reciprocal_shift hh h0 hk hl]

lemma gain_pos_iff (hk : 0 < k) : Physical h k ↔ 0 < reciprocal h k := by
  rw [normalize h hk,stable_beta,reciprocal_eq hk,div_pos_iff_of_pos_right hk]

include hh h0 in
theorem extend_gain (hk : 0 < k) (g : Physical h k) : ∃ l > k, Physical h l := by
  have r := (gain_pos_iff hk).mp g
  obtain ⟨b,hb,ub⟩ := exists_between (show max 0 (k⁻¹-reciprocal h k) < k⁻¹ from
    max_lt (by positivity) (by linarith))
  obtain ⟨bp,lt⟩ := max_lt_iff.mp hb
  have bl := inv_pos.mpr bp
  refine ⟨b⁻¹,by simpa using (one_div_lt_one_div_of_lt bp ub), (gain_pos_iff bl).mpr ?_⟩
  have e := reciprocal_shift hh h0 hk bl
  rw [inv_inv,abs_of_pos (sub_pos.mpr ub)] at e
  linarith

include hh h0 in
theorem endpoint_failure
    (hb : BddAbove (insert 0 {a : ℝ | 0 < a ∧ Physical h a}))
    (hp : 0 < Grid.kAS h) : ¬ Physical h (Grid.kAS h) := by
  intro g
  obtain ⟨l,lt,s⟩ := extend_gain hh h0 hp g
  exact lt.not_ge (le_csSup hb (Set.mem_insert_of_mem _ ⟨hp.trans lt,s⟩))

include hh h0 in
theorem gain_blowup
    (hb : BddAbove (insert 0 {a : ℝ | 0 < a ∧ Physical h a}))
    (hk : 0 < k) (lt : k < Grid.kAS h) :
    ENNReal.ofReal (k * Grid.kAS h / (Grid.kAS h - k)) ≤ gammaStar h k := by
  have hp := hk.trans lt
  have z := endpoint_failure hh h0 hb hp
  have w : reciprocal h (Grid.kAS h) = 0 :=
    le_antisymm (le_of_not_gt (mt (gain_pos_iff hp).mpr z)) ENNReal.toReal_nonneg
  have d := reciprocal_shift hh h0 hk hp
  have eq : k⁻¹ - (Grid.kAS h)⁻¹ = (Grid.kAS h - k)/(k * Grid.kAS h) := by
    field_simp
  rw [w,zero_add,eq,abs_of_pos (div_pos (sub_pos.mpr lt) (mul_pos hk hp))] at d
  by_cases top : gammaStar h k = ⊤
  · rw [top];exact le_top
  have r : 0 < reciprocal h k := (gain_pos_iff hk).mp ((exists_common hk).mpr (by
    by_contra neg
    exact top (by simp [gammaStar,neg])))
  apply ENNReal.ofReal_le_of_le_toReal
  rw [reciprocal,ENNReal.toReal_inv] at d r
  have t := inv_anti₀ r d
  rwa [inv_div,inv_inv] at t
include hh h0 in
theorem endpoint_witness
    (hb : BddAbove (insert 0 {a : ℝ | 0 < a ∧ Physical h a}))
    (hp : 0 < Grid.kAS h) :
    ∃ (φ : ℝ → ℝ) (d : Sig), φ 0 = 0 ∧
      (∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ Grid.kAS h * (b-a)) ∧
      FiniteEnergy (energy ℝ) d ∧ ¬ FiniteEnergy (energy ℝ) (φ ∘ solve h φ 1 d) :=
  (witness_iff hp h0 hh).mp ((Recovery.equivalence hp h0 hh).2.2.1.mpr
    (endpoint_failure hh h0 hb hp))
end DiscreteIQC.IO.Gap
open DiscreteIQC.IO.Gap
#print axioms residual_shift
#print axioms reciprocal_lipschitz
#print axioms extend_gain
#print axioms endpoint_failure
#print axioms gain_blowup
#check reciprocal_lipschitz
#check endpoint_failure
#check gain_blowup
#print axioms endpoint_witness
#check endpoint_witness
