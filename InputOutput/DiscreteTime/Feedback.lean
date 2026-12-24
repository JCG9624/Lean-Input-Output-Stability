module
public import InputOutput.DiscreteTime.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eliminating the second disturbance
Signals are unrestricted sequences. Every gain statement holds at each finite horizon.
-/
@[expose] public section
namespace DiscreteIQC
variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

theorem en_add (x y : Signal X) (N : ℕ) :
    en (energy X) (x+y) N ≤ 2 * en (energy X) x N + 2 * en (energy X) y N := by
  induction N with
  | zero => simp [en]
  | succ n ih =>
    rw [en, en, en]
    simp only [energy, Pi.add_apply] at ih ⊢
    linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x n) (y n)) 2,
      sq_nonneg (‖x n‖ - ‖y n‖)]

theorem en_nonneg (x : Signal X) (N : ℕ) : 0 ≤ en (energy X) x N :=
  en_mono (energy X) x (Nat.zero_le N)

theorem cut_add (x y : Signal X) (N : ℕ) :
    cut N (x+y) = cut N x + cut N y := by
  funext i
  by_cases h : i < N <;> simp [cut,h]

theorem IsCausal.agree {F : Signal X → Signal Y} (h : IsCausal F)
    {x y : Signal X} {N : ℕ} (he : cut N x = cut N y) :
    cut N (F x) = cut N (F y) := by
  rw [← h N x, he, h N y]

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]
variable (G : Signal Y →ₗ[ℝ] Signal X) (D : Signal X → Signal Y)

/-- For any homotopy parameter, the second input is absorbed into the first.
No gain assumption is needed for this identity. -/
theorem eliminate_e (t : ℝ) (v : Signal X) (w : Signal Y) (f : Signal X) (e : Signal Y) :
    (v = G w + f ∧ w = t • D v + e) ↔
    (residual (G ∘ D) t v = f + G e ∧ w = t • D v + e) := by
  have hr : residual (G ∘ D) t v = v - t • G (D v) := rfl
  rw [hr, sub_eq_iff_eq_add]
  constructor
  · rintro ⟨hv, hw⟩
    rw [hw, map_add, map_smul] at hv
    exact ⟨hv.trans (by ac_rfl), hw⟩
  · rintro ⟨hv, hw⟩
    refine ⟨?_, hw⟩
    rw [hw, map_add, map_smul]
    exact hv.trans (by ac_rfl)

/-- Well-posedness and gain for the two-input loop at t = 1.
The component maps give the unique solution and preserve agreement of prefixes. -/
structure ClosedLoop (k : ℝ) where
  V : Signal X → Signal Y → Signal X
  W : Signal X → Signal Y → Signal Y
  solves : ∀ f e, V f e = G (W f e) + f ∧ W f e = D (V f e) + e
  unique : ∀ f e v w, v = G w + f → w = D v + e → v = V f e ∧ w = W f e
  causal : ∀ N f e f' e', cut N f = cut N f' → cut N e = cut N e' →
    cut N (V f e) = cut N (V f' e') ∧ cut N (W f e) = cut N (W f' e')
  nonneg : 0 ≤ k
  bound : ∀ f e N, en (energy X) (V f e) N + en (energy Y) (W f e) N ≤
    k * (en (energy X) f N + en (energy Y) e N)

variable {G D} {a d k ε : ℝ}

/-- The constant is a squared gain, with no claim of optimality. -/
def restore_e (hg : GainSq G a) (hd : GainSq D d)
    (cg : IsCausal G) (cd : IsCausal D)
    (p : WellPosed (residual (G ∘ D) 1)) (hk : GainSq p.solve k) :
    ClosedLoop G D ((1+2*d)*k*(2*(1+a))+2) := by
  let V := fun f e => p.solve (f + G e)
  let W := fun f e => D (V f e) + e
  have ha := hg.1
  have hb := hd.1
  have hc := hk.1
  refine ⟨V, W, ?_, ?_, ?_, ?_, ?_⟩
  · intro f e
    simpa only [one_smul] using (eliminate_e G D 1 (V f e) (W f e) f e).mpr
      ⟨p.right _, by simp [W]⟩
  · intro f e v w hv hw
    have hr := ((eliminate_e G D 1 v w f e).mp ⟨hv, by simpa using hw⟩).1
    have he : v = V f e := (p.left v).symm.trans (congrArg p.solve hr)
    exact ⟨he, hw.trans (by rw [he])⟩
  · intro N f e f' e' hf he
    have cv : IsCausal p.solve := p.causal
    have hv : cut N (V f e) = cut N (V f' e') :=
      cv.agree (by rw [cut_add, cut_add, hf, cg.agree he])
    exact ⟨hv, by unfold W; rw [cut_add, cut_add, he, cd.agree hv]⟩
  · positivity
  · intro f e N
    have hf := en_nonneg f N
    have he := en_nonneg e N
    have hu : en (energy X) (f + G e) N ≤
        2*(1+a)*(en (energy X) f N + en (energy Y) e N) := by
      linarith [en_add f (G e) N, hg.2 e N, mul_nonneg ha hf]
    have hv := (hk.2 (f + G e) N).trans (mul_le_mul_of_nonneg_left hu hc)
    have hw := en_add (D (V f e)) e N
    unfold W
    change en (energy X) (V f e) N ≤ _ at hv
    linarith only [hf, hw, hd.2 (V f e) N,
      mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+2*d by linarith)]

theorem feedback_iqc (hg : GainSq G a) (hd : GainSq D d)
    (cg : IsCausal G) (cd : IsCausal D)
    (B : Form (Seq₂ X) (Seq₂ Y)) (he : 0 < ε)
    (iqc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v, 0 ≤ Q B v (t • hd.restrict₂ v))
    (strict : ∀ w, Q B (hg.restrict₂ w) w ≤ -ε * ‖w‖^2)
    (wp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → WellPosed (residual (G ∘ D) t)) :
    ∃ K : ℝ, Nonempty (ClosedLoop G D K) := by
  obtain ⟨_, hk⟩ := reduced_iqc hg hd (fun t _ _ w => G.map_smul t w) B he iqc strict wp
  exact ⟨_, ⟨restore_e hg hd cg cd (wp 1 zero_le_one le_rfl) hk⟩⟩

end DiscreteIQC
