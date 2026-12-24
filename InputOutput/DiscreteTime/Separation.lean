module
public import InputOutput.DiscreteTime.Homotopy
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quadratic separation for the soft IQC theorem
The product carries the maximum norm. No symmetry of B is needed.
Only the final section uses one-sided discrete time.
-/
@[expose] public section
namespace DiscreteIQC
section Abstract
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev Form (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ

def Q (B : Form V W) (v : V) (w : W) := B (v,w) (v,w)

/-- Exact two-term perturbation identity. -/
theorem Q_sub (B : Form V W) (v u : V) (w : W) :
    Q B v w - Q B u w =
    B (v-u,0) (v,w) + B (u,w) (v-u,0) := by
  have he : (v-u,(0:W)) = (v,w) - (u,w) := by simp
  rw [he, map_sub, sub_apply, map_sub]
  unfold Q
  ring

/-- Uniform in the nonlinearity and the homotopy parameter.
Here g bounds max(‖Gw‖, ‖w‖)/‖w‖ for nonzero w. -/
theorem quadratic_separator (B : Form V W) {g ε : ℝ} (hg : 1 ≤ g) (he : 0 < ε)
    (v u : V) (w : W) (hu : ‖u‖ ≤ g * ‖w‖)
    (pos : 0 ≤ Q B v w) (neg : Q B u w ≤ -ε * ‖w‖^2) :
    ‖v‖ ≤ (1 + g * max 1 (‖B‖ * (2*g+1) / ε)) * ‖v-u‖ := by
  have g0 : 0 ≤ g := by linarith
  have tri : ‖v‖ ≤ ‖v-u‖ + ‖u‖ := by
    simpa using norm_add_le (v-u) u
  suffices hw : ‖w‖ ≤ max 1 (‖B‖ * (2*g+1) / ε) * ‖v-u‖ by
    linarith [mul_le_mul_of_nonneg_left hw g0]
  rcases le_or_gt ‖w‖ ‖v-u‖ with small | large
  · exact small.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
  have wp := lt_of_le_of_lt (norm_nonneg _) large
  have wg := le_mul_of_one_le_left wp.le hg
  have hy : ‖(u,w)‖ ≤ g * ‖w‖ := by rw [Prod.norm_mk]; exact max_le hu wg
  have hz : ‖(v,w)‖ ≤ (g+1) * ‖w‖ := by
    rw [Prod.norm_mk]; apply max_le <;> linarith
  have bound (a b : V × W) : B a b ≤ ‖B‖ * ‖a‖ * ‖b‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using B.le_opNorm₂ a b)
  have hr : ‖(v-u,(0:W))‖ = ‖v-u‖ := by simp [Prod.norm_mk]
  have h1 := (bound (v-u,0) (v,w)).trans
    (mul_le_mul_of_nonneg_left hz (mul_nonneg B.opNorm_nonneg (norm_nonneg _)))
  have h2 := (bound (u,w) (v-u,0)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy B.opNorm_nonneg) (norm_nonneg _))
  rw [hr] at h1 h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  apply le_of_mul_le_mul_right _ wp
  linarith only [pos, neg, Q_sub B v u w, h1, h2]

end Abstract

abbrev Seq₂ (X : Type) [NormedAddCommGroup X] := lp (fun _ : ℕ => X) 2
variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

theorem finite_iff_mem (x : Signal X) :
    FiniteEnergy (energy X) x ↔ Memℓp x 2 := by
  rw [finiteEnergy_iff, memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp

theorem bounded_iff_norm (x : Seq₂ X) (b : ℝ) :
    BoundedBy (energy X) x b ↔ ‖x‖^2 ≤ b := by
  have hn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
  simp at hn
  rw [hn]
  have hs := (finiteEnergy_iff _).mp ((finite_iff_mem _).mpr (lp.memℓp x))
  constructor
  · exact fun h => hs.tsum_le_of_sum_range_le (fun n => by rw [← en_eq_sum]; exact h n)
  · intro h n
    rw [en_eq_sum]
    exact (hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans h

/-- Restrict an extended-space operator to square-summable inputs. -/
def GainSq.restrict₂ {F : Signal X → Signal Y} {a : ℝ} (hf : GainSq F a)
    (x : Seq₂ X) : Seq₂ Y :=
  ⟨F x, (finite_iff_mem _).mp (hf.maps_finite ((finite_iff_mem _).mpr (lp.memℓp x)))⟩

theorem GainSq.norm_bound {F : Signal X → Signal Y} {a : ℝ} (hf : GainSq F a)
    (x : Seq₂ X) : ‖hf.restrict₂ x‖ ≤ max 1 (Real.sqrt a) * ‖x‖ := by
  have hx := (bounded_iff_norm x _).mpr (le_refl _)
  have hy : ‖hf.restrict₂ x‖^2 ≤ a * ‖x‖^2 :=
    (bounded_iff_norm _ _).mp (fun n =>
      (hf.2 x n).trans (mul_le_mul_of_nonneg_left (hx n) hf.1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt hf.1]
  exact hy

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]
variable {G : Signal Y → Signal X} {D : Signal X → Signal Y} {a d ε : ℝ}

/-- The soft IQC and strict graph inequality imply the estimate needed by
continuation. Only scalar homogeneity of G on [0,1] is used here. -/
theorem uniform_estimate (hg : GainSq G a) (hd : GainSq D d)
    (hom : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ w, G (t • w) = t • G w)
    (B : Form (Seq₂ X) (Seq₂ Y)) (he : 0 < ε)
    (iqc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v, 0 ≤ Q B v (t • hd.restrict₂ v))
    (strict : ∀ w, Q B (hg.restrict₂ w) w ≤ -ε * ‖w‖^2) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Estimate (energy X) (residual (G ∘ D) t) (k * ·) := by
  let g := max 1 (Real.sqrt a)
  let c := 1 + g * max 1 (‖B‖ * (2*g+1) / ε)
  refine ⟨c^2, sq_nonneg _, ?_⟩
  intro t ht ht' x hx b hb
  let v : Seq₂ X := ⟨x, (finite_iff_mem _).mp hx⟩
  let w := t • hd.restrict₂ v
  let u := hg.restrict₂ w
  have sep : ‖v‖ ≤ c * ‖v-u‖ := quadratic_separator B
    (le_max_left 1 (Real.sqrt a)) he v u w (hg.norm_bound w) (iqc t ht ht' v) (strict w)
  have diff : (⇑(v-u) : Signal X) = residual (G ∘ D) t x := by
    change x - G (t • D x) = _
    rw [hom t ht ht']
    rfl
  have hr : ‖v-u‖^2 ≤ b := (bounded_iff_norm _ _).mp (by rw [diff]; exact hb)
  apply (bounded_iff_norm v _).mpr
  have hs := pow_le_pow_left₀ (norm_nonneg _) sep 2
  rw [mul_pow] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hr (sq_nonneg _))

/-- Finite gain of the reduced inverse (I - G ∘ D)⁻¹ from a soft separator. -/
theorem reduced_iqc (hg : GainSq G a) (hd : GainSq D d)
    (hom : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ w, G (t • w) = t • G w)
    (B : Form (Seq₂ X) (Seq₂ Y)) (he : 0 < ε)
    (iqc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v, 0 ≤ Q B v (t • hd.restrict₂ v))
    (strict : ∀ w, Q B (hg.restrict₂ w) w ≤ -ε * ‖w‖^2)
    (wp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → WellPosed (residual (G ∘ D) t)) :
    ∃ k : ℝ, GainSq (wp 1 zero_le_one le_rfl).solve k := by
  obtain ⟨k, hk, est⟩ := uniform_estimate hg hd hom B he iqc strict
  exact ⟨k, endpoint _ (hg.comp hd) hk wp est⟩

end DiscreteIQC
