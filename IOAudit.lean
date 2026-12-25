import InputOutput
open DiscreteIQC.IO DiscreteIQC.OZF Finset

-- A zero plant admits the test.
example : Test (0 : ℕ → ℝ) := by
  apply (convolution_iff _ rfl (by simp)).mp
  refine ⟨1,one_pos,?_⟩
  intro N φ hp s
  have he : sectionMap 0 N (φ ∘ s) = 0 := by ext; simp [sectionMap]
  rw [he,sub_zero,one_mul]
  apply sum_le_sum
  intro i _
  have h := graph hp s i.succ 0
  simp only [anchor_succ,anchor_zero,sub_zero] at h
  nlinarith! [sq_nonneg (s i - (φ ∘ s) i)]

-- A unit delay with unit positive feedback fails the test.
def unitDelay (k : ℕ) : ℝ := if k = 1 then 1 else 0
example : ¬ Test unitDelay := by
  have hs : Summable (fun k => ‖unitDelay k‖) := by
    apply summable_of_ne_finset_zero (s:={1})
    intro k hk
    simp at hk
    simp [unitDelay,hk]
  rw [← convolution_iff _ (by simp [unitDelay]) hs]
  rintro ⟨g,_,hp⟩
  obtain ⟨n,hn⟩ := exists_nat_gt g
  have h := hp (n+1) id (by simp [Slope,monotone_id,monotone_const]) (fun _ => 1)
  have he (i : Fin (n+1)) : sectionMap unitDelay (n+1) (fun _ => 1) i =
      if i.val = 0 then 0 else 1 := by
    change (∑ k : Fin (i.val+1), unitDelay k.val * 1) = _
    rw [Fin.sum_univ_eq_sum_range (fun k => unitDelay k * 1)]
    by_cases hi : i.val = 0
    · simp [hi,unitDelay]
    · simp [unitDelay,mem_range,hi,show 1 < i.val+1 by omega]
  change DiscreteIQC.IO.sq (fun _ : Fin (n+1) => 1) ≤
    g * DiscreteIQC.IO.sq ((fun _ => 1) - sectionMap unitDelay (n+1) (fun _ => 1)) at h
  simp [DiscreteIQC.IO.sq,Fin.sum_univ_succ,he] at h
  linarith

#print axioms DiscreteIQC.IO.physical_iff
