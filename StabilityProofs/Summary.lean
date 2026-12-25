import StabilityProofs.Theorem
import StabilityProofs.Lower
import StabilityProofs.Witness5
import StabilityProofs.Witness10

namespace Multi

def Through (P : Plant) (N : ℕ) (k : ℝ) := ∃ p, 0 < p ∧ p ≤ N ∧ Cycle P p k

theorem Cycle.mono {P : Plant} {p : ℕ} {k l : ℝ} (w : Cycle P p k) (h : k ≤ l) :
    Cycle P p l := by
  obtain ⟨f,s,y,⟨z,d⟩,t⟩ := w
  refine ⟨f,s,y,⟨z,fun a b e => ?_⟩,t⟩
  exact ⟨(d a b e).1,(d a b e).2.trans (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr e))⟩

theorem M10_sharp (k : ℝ) : Through P10 10 k ↔ k10 ≤ k := by
  constructor
  · rintro ⟨p,h,l,w⟩
    exact le_of_not_gt fun e => M10_lower h l e w
  · exact fun h => ⟨10,by decide,le_rfl,M10.cycle.mono h⟩

theorem M5_bracket : ¬ Through P5 5 l5 ∧ Through P5 5 k5 ∧ k5 - l5 = 1/10000000 := by
  refine ⟨?_,⟨5,by decide,le_rfl,M5.cycle⟩,by norm_num [k5,l5]⟩
  rintro ⟨p,h,l,w⟩
  exact M5_lower h l le_rfl w

end Multi
