module

public import InputOutput.DiscreteTime.Continuation
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # One-sided discrete-time energy and finite gain
The sample spaces can differ. The squared gain convention avoids square roots.
-/
@[expose] public section
namespace DiscreteIQC
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedAddCommGroup Z]

def energy (X : Type) [NormedAddCommGroup X] : Energy X ℝ where
  sq x := ‖x‖ ^ 2
  zero_cost a := by simp
  grows a x := le_add_of_nonneg_right (sq_nonneg _)

theorem en_eq_sum (x : Signal X) (N : ℕ) :
    en (energy X) x N = ∑ n ∈ Finset.range N, ‖x n‖ ^ 2 := by
  induction N with
  | zero => simp [en]
  | succ n ih => rw [en, ih, Finset.sum_range_succ]; rfl

theorem finiteEnergy_iff (x : Signal X) :
    FiniteEnergy (energy X) x ↔ Summable (fun n => ‖x n‖ ^ 2) := by
  constructor
  · rintro ⟨b, hb⟩
    exact summable_of_sum_range_le (fun _ => sq_nonneg _) (c := b)
      (fun N => by rw [← en_eq_sum]; exact hb N)
  · intro h
    refine ⟨∑' n, ‖x n‖ ^ 2, fun N => ?_⟩
    rw [en_eq_sum]
    exact h.sum_le_tsum _ (fun _ _ => sq_nonneg _)

/-- Agreement up to time N-1 determines the first N output samples. -/
def IsCausal (F : Signal X → Signal Y) : Prop :=
  ∀ N x, cut N (F (cut N x)) = cut N (F x)

theorem causal_iff (F : Signal X → Signal X) : IsCausal F ↔ Causal F := Iff.rfl

def GainSq (F : Signal X → Signal Y) (k : ℝ) : Prop :=
  0 ≤ k ∧ ∀ x N, en (energy Y) (F x) N ≤ k * en (energy X) x N

theorem GainSq.maps_finite {F : Signal X → Signal Y} {k : ℝ}
    (h : GainSq F k) {x : Signal X} (hx : FiniteEnergy (energy X) x) :
    FiniteEnergy (energy Y) (F x) := by
  obtain ⟨b, hb⟩ := hx
  exact ⟨k*b, fun N => (h.2 x N).trans (mul_le_mul_of_nonneg_left (hb N) h.1)⟩

theorem GainSq.comp {G : Signal Y → Signal Z} {F : Signal X → Signal Y}
    {a b : ℝ} (hg : GainSq G a) (hf : GainSq F b) : GainSq (G ∘ F) (a*b) := by
  refine ⟨mul_nonneg hg.1 hf.1, fun x N => ?_⟩
  rw [mul_assoc]
  exact (hg.2 (F x) N).trans (mul_le_mul_of_nonneg_left (hf.2 x N) hg.1)

theorem IsCausal.comp {G : Signal Y → Signal Z} {F : Signal X → Signal Y}
    (hg : IsCausal G) (hf : IsCausal F) : IsCausal (G ∘ F) := by
  intro N x
  simp only [Function.comp_apply]
  rw [← hg N (F (cut N x)), hf N x, hg N (F x)]

end DiscreteIQC
