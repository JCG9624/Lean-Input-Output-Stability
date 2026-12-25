import StabilityProofs.Witness5
import StabilityProofs.Witness10
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Multi
def Single (y : Sig) : Prop := ∃ a b w d : ℝ, ∀ t : ℕ,
  y t = d + a * Real.cos (w*t) + b * Real.sin (w*t)

theorem rec_of_single {y : Sig} (h : Single y) :
    ∃ c e : ℝ, ∀ t, y (t+2) + y t = c*y (t+1) + e := by
  obtain ⟨a,b,w,d,h⟩ := h
  refine ⟨2*Real.cos w, 2*d*(1-Real.cos w),fun t => ?_⟩
  rw [h,h,h]
  push_cast
  rw [show w*(t+2:ℝ) = w*(t+1:ℝ)+w by ring, Real.cos_add, Real.sin_add]
  have c := Real.cos_sub (w*(t+1:ℝ)) w
  have s := Real.sin_sub (w*(t+1:ℝ)) w
  rw [show w*(t+1:ℝ)-w=w*t by ring] at c s
  rw [c,s]
  ring

theorem M5.multiharmonic : ¬ Single M5.y := by
  intro h
  obtain ⟨c,e,f⟩ := rec_of_single h
  have a := f 0
  have b := f 1
  have d := f 2
  norm_num [M5.y] at a b d
  linarith only [a,b,d]

theorem M10.multiharmonic : ¬ Single M10.y := by
  intro h
  obtain ⟨c,e,f⟩ := rec_of_single h
  have a := f 1
  have b := f 2
  have d := f 3
  have j := f 0
  norm_num [M10.y] at a b d j
  linarith only [a,b,d,j]
end Multi
