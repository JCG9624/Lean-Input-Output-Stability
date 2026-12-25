module
public import InputOutput.DiscreteTime.OZF
import Mathlib.Tactic.Ring

/-! # The two-sample full block of Lecture 8, t = 3/4 -/
@[expose] public noncomputable section
namespace DiscreteIQC.OZF.Example

def B : Mat 2 := !![3/4, 1; -2, 3/4]
def candidate : Block 2 := Matrix.fromBlocks 1 B.transpose B 1

def q (a b c d : ℝ) :=
  a^2 + b^2 + c^2 + d^2 + 2 * (3/4*(a*c+b*d) + b*c - 2*a*d)

theorem eval (x y : Vec 2) : full candidate x y = q (x 0) (x 1) (y 0) (y 1) := by
  simp [full,quad,candidate,Matrix.mulVec,
    dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,B,q,Matrix.one_apply]
  ring

theorem orderedCase {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : 0 ≤ a*c) (hu : 0 ≤ a+c) :
    0 ≤ q a b c d := by
  have a0 : 0 ≤ a := by nlinarith
  have c0 : 0 ≤ c := by nlinarith
  unfold q
  nlinarith only [sq_nonneg (d-5/4*a),sq_nonneg a,sq_nonneg c,
    mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b+a by linarith),
    mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ d by linarith),
    mul_nonneg (sub_nonneg.mpr hab) c0,ha]

theorem reverseCase {a b c d : ℝ} (hab : b ≤ a) (hcd : d ≤ c)
    (hb : 0 ≤ b*d) (hu : 0 ≤ b+d) :
    0 ≤ q a b c d := by
  have b0 : 0 ≤ b := by nlinarith
  have d0 : 0 ≤ d := by nlinarith
  unfold q
  nlinarith only [sq_nonneg (a-5/4*d),sq_nonneg d,sq_nonneg b,
    mul_nonneg (sub_nonneg.mpr hcd) (show 0 ≤ c+d by linarith),
    mul_nonneg (sub_nonneg.mpr hcd) (show 0 ≤ a by linarith),
    mul_nonneg (sub_nonneg.mpr hcd) b0,hb]

theorem mixed {a b c d : ℝ} (ha : 0 ≤ a*c) (hb : 0 ≤ b*d)
    (hl : a+c ≤ 0) (hr : 0 ≤ b+d) : 0 ≤ q a b c d := by
  have a0 : a ≤ 0 := by nlinarith
  have d0 : 0 ≤ d := by nlinarith
  unfold q
  nlinarith only [ha,hb,sq_nonneg (b+c),sq_nonneg a,sq_nonneg d,
    mul_nonpos_of_nonpos_of_nonneg a0 d0]

theorem forward {a b c d : ℝ} (ha : 0 ≤ a*c) (hb : 0 ≤ b*d)
    (he : 0 ≤ (a-b)*(c-d)) (hs : a+c ≤ b+d) : 0 ≤ q a b c d := by
  have hab : a ≤ b := by nlinarith
  have hcd : c ≤ d := by nlinarith
  rcases le_total 0 (a+c) with h|h
  · exact orderedCase hab hcd ha h
  rcases le_total 0 (b+d) with h'|h'
  · exact mixed ha hb h h'
  have e := reverseCase (a := -a) (b := -b) (c := -c) (d := -d)
    (by linarith) (by linarith) (by nlinarith) (by linarith)
  unfold q at *
  linarith

theorem valid : Valid (full candidate) := by
  intro x y h
  rw [eval]
  have ha : 0 ≤ x 0 * y 0 := by simpa only [anchor_succ,anchor_zero,sub_zero] using h (Fin.succ (0 : Fin 2)) 0
  have hb : 0 ≤ x 1 * y 1 := by simpa only [anchor_succ,anchor_zero,sub_zero] using h (Fin.succ (1 : Fin 2)) 0
  have he : 0 ≤ (x 0 - x 1)*(y 0 - y 1) := by
    simpa only [anchor_succ,anchor_zero,sub_zero] using h (Fin.succ (0 : Fin 2)) (Fin.succ (1 : Fin 2))
  rcases le_total (x 0 + y 0) (x 1 + y 1) with hs|hs
  · exact forward ha hb he hs
  have e := forward (a := -x 0) (b := -x 1) (c := -y 0) (d := -y 1)
    (by nlinarith) (by nlinarith) (by nlinarith) (by linarith)
  unfold q at *
  linarith

theorem certificate : Certificate candidate := (full_iff _).mp valid

/-- Two unrestricted test vectors suffice to rule out a PSD remainder. -/
theorem beyond : ¬ ∃ M : Mat 2, DHD M ∧ ∀ x y, 0 ≤ full candidate x y - cross M x y := by
  rintro ⟨M,hm,h⟩
  have h₁ := h ![1,0] ![0,1]
  have h₂ := h ![0,1] ![-1,1/4]
  have h₃ := hm.2.1 1
  have h₄ := hm.1 0 1 (by decide)
  simp [eval,q,cross,Fin.sum_univ_two] at h₁ h₂ h₃
  linarith

end DiscreteIQC.OZF.Example
