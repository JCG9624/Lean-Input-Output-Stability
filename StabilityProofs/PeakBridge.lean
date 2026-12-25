import StabilityProofs.NineSample

namespace Andrey
set_option maxHeartbeats 2000000

/-- Nine actual samples and the origin in slot 9. The first two inputs
    are free. A positive last sample cannot attain the absolute maximum. -/
theorem nineSample (s y : Fin 10 → ℝ) (κ : ℝ) (hk : κ < 73/34)
    (a : s 9 = 0) (b : y 9 = 0)
    (slope : ∀ i j, s i ≤ s j → y i ≤ y j ∧ y j - y i ≤ κ * (s j - s i))
    (r2 : 10*s 2 + 18*s 1 + 9*s 0 = 11*y 1 + 6*y 0)
    (r3 : 10*s 3 + 18*s 2 + 9*s 1 = 11*y 2 + 6*y 1)
    (r4 : 10*s 4 + 18*s 3 + 9*s 2 = 11*y 3 + 6*y 2)
    (r5 : 10*s 5 + 18*s 4 + 9*s 3 = 11*y 4 + 6*y 3)
    (r6 : 10*s 6 + 18*s 5 + 9*s 4 = 11*y 5 + 6*y 4)
    (r7 : 10*s 7 + 18*s 6 + 9*s 5 = 11*y 6 + 6*y 5)
    (r8 : 10*s 8 + 18*s 7 + 9*s 6 = 11*y 7 + 6*y 6)
    (pos : 0 < s 8) (peak : ∀ i, |s i| ≤ s 8) : False := by
  let x := fun i => 73*s i - 34*y i
  have mx (i j) (h : s i < s j) : x i < x j := by
    have q := mul_lt_mul_of_pos_right hk (sub_pos.mpr h)
    unfold x
    linarith only [q,(slope i j h.le).2]
  have order (i j) : (y j ≤ y i ∧ x j < x i) ∨ (y i ≤ y j ∧ x i ≤ x j) := by
    rcases lt_trichotomy (s i) (s j) with l|l|l
    · exact Or.inr ⟨(slope i j l.le).1,(mx i j l).le⟩
    · right
      have e := (slope i j l.le).1
      have d := (slope j i l.ge).1
      refine ⟨e,?_⟩
      unfold x
      linarith only [e,d,l]
    exact Or.inl ⟨(slope j i l.le).1,mx j i l⟩
  have upper (i) := (le_abs_self (s i)).trans (peak i)
  have my (i) := (slope i 8 (upper i)).1
  have ux (i) : x i ≤ x 8 := by
    rcases (upper i).lt_or_eq with l|l
    · exact (mx i 8 l).le
    have q := (slope 8 i l.ge).1
    unfold x
    linarith only [q,l]
  have lo (i) : 0 ≤ (x 8 + 34*y 8) + (x i + 34*y i) := by
    unfold x
    linarith only [(abs_le.mp (peak i)).1]
  apply noPeak x y (by simp [x,a,b]) b
  · unfold x; linarith only [r2]
  · unfold x; linarith only [r3]
  · unfold x; linarith only [r4]
  · unfold x; linarith only [r5]
  · unfold x; linarith only [r6]
  · unfold x; linarith only [r7]
  · unfold x; linarith only [r8]
  · exact order
  · unfold x; linarith only [pos]
  · exact my 0
  · exact ux 0
  · exact lo 0
  · exact my 1
  · exact ux 1
  · exact lo 1
  · exact my 2
  · exact ux 2
  · exact lo 2
  · exact my 3
  · exact ux 3
  · exact lo 3
  · exact my 4
  · exact ux 4
  · exact lo 4
  · exact my 5
  · exact ux 5
  · exact lo 5
  · exact my 6
  · exact ux 6
  · exact lo 6
  · exact my 7
  · exact ux 7
  · exact lo 7
  · exact my 9
  · exact ux 9
  · exact lo 9

end Andrey
#print axioms Andrey.nineSample
