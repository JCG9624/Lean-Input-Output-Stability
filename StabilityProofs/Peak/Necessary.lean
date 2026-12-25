import StabilityProofs.Peak.Restart
noncomputable section
namespace Peak
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset Filter
open scoped Topology
set_option maxHeartbeats 1500000
variable {h s y : Sig}

theorem smallMiss (hy : ∀ i, |y i| ≤ 1) (a n j : ℕ) :
    ∑ t ∈ range n, miss y a n t j ^ 2 ≤ (j:ℝ) := by
  have u : (∑ t ∈ range n, miss y a n t j ^ 2) ≤
      ∑ t ∈ range (j+n), miss y a n t j ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
  rw [sum_range_add,sum_eq_zero (s:=range n) (f:=fun t => miss y a n (j+t) j ^ 2)
    (fun t _ => by simp [miss]),add_zero] at u
  refine u.trans (le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) ?_) (by simp))
  intro t ht
  simp only [miss,mem_range.mp ht,ite_true]
  nlinarith [sq_le_sq.mpr (show |y (a+(n-1-t)+j)| ≤ |(1:ℝ)| by simpa using hy (a+(n-1-t)+j))]

theorem longMiss (b : ∀ i, |y i| ≤ |s i|) (a n j : ℕ) :
    ∑ t ∈ range n, miss y a n t j ^ 2 ≤ seg s (a+j) n := by
  unfold seg
  rw [← sum_range_reflect (fun i => s (a+j+i)^2) n]
  refine sum_le_sum fun t _ => ?_
  unfold miss
  split
  · rw [show a+(n-1-t)+j = a+j+(n-1-t) by omega]
    exact sq_le_sq.mpr (b _)
  simpa using sq_nonneg (s (a+j+(n-1-t)))

theorem tailMiss (b : ∀ i, |y i| ≤ |s i|) (hs : Summable (fun i => s i ^ 2))
    (n j : ℕ) : ∑ t ∈ range n, miss y 0 n t j ^ 2 ≤ ∑' k, s (k+n)^2 := by
  have l := (summable_nat_add_iff n).mpr hs
  have a : (∑ t ∈ range n, miss y 0 n t j ^ 2) ≤
      ∑ t ∈ range (j+n), miss y 0 n t j ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
  rw [sum_range_add,sum_eq_zero (s:=range n) (f:=fun t => miss y 0 n (j+t) j ^ 2)
    (fun t _ => by simp [miss]),add_zero] at a
  -- keep only the indices inside the block
  by_cases hj : j ≤ n
  · refine le_trans ?_ (l.sum_le_tsum (range j) (fun _ _ => sq_nonneg _))
    rw [← sum_range_reflect (fun k => s (k+n)^2) j]
    refine a.trans (sum_le_sum fun t ht => ?_)
    have := mem_range.mp ht
    rw [miss,ite_eq_left this,show 0+(n-1-t)+j = j-1-t+n by omega]
    exact sq_le_sq.mpr (b _)
  -- the remaining case uses a translated subinterval
  have u := l.sum_le_tsum (Ico (j-n) (j-n+n)) (fun _ _ => sq_nonneg _)
  rw [sum_Ico_eq_sum_range] at u
  simp only [Nat.add_sub_cancel_left] at u
  exact (longMiss b 0 n j).trans ((le_of_eq (sum_congr rfl fun i _ => by
    rw [show 0+j+i = j-n+i+n by omega])).trans u)

def Individual (h : Sig) := ∀ φ, Slope φ → ∃ g : ℝ, 0 < g ∧
  ∀ u : Sig, ∀ n, E u n ≤ g * E (u-conv h (φ ∘ u)) n

theorem noPast (hh : Summable fun k => ‖h k‖) (hi : Individual h) : ¬ Past h := by
  rintro ⟨⟨s,y⟩,⟨z,grf,bs⟩,p⟩
  change s 0 = 1 at z
  change ∀ i, |s i| ≤ 1 at bs
  obtain ⟨φ,hf,e⟩ := grf.realize bs
  obtain ⟨g,hg,gain⟩ := hi _ hf
  have bys (i) : |y i| ≤ |s i| := coord (grf.1 i)
  have by1 (i) := (bys i).trans (bs i)
  let H := mass h 0
  have l : Tendsto (fun j => g * H * mass h j) atTop (𝓝 0) := by
    simpa using (mass_lim h).const_mul (g*H)
  obtain ⟨J,hJ⟩ := (l.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  change g * H * mass h J < 1/2 at hJ
  have hs : Summable (fun i => s i ^ 2) := by
    refine summable_of_sum_range_le (fun _ => sq_nonneg _) (c:=2*g*H*H*J) ?_
    intro n
    let S := Set.range (fun a => seg s a n)
    let B := sSup S
    have bd : BddAbove S := by
      refine ⟨(n:ℝ),?_⟩
      rintro _ ⟨a,rfl⟩
      unfold seg
      apply le_trans (sum_le_sum (g:=fun _ => (1:ℝ)^2) (fun i _ =>
        sq_le_sq.mpr (by simpa using bs (a+i))))
      simp
    have ub (a) : seg s a n ≤ B := le_csSup bd ⟨a,rfl⟩
    have hB : 0 ≤ B := (show 0 ≤ seg s 0 n from sum_nonneg fun _ _ => sq_nonneg _).trans (ub 0)
    have c : B ≤ g * (H * (H * J + mass h J * B)) := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨a,rfl⟩
      exact restart hh p e hg gain a n J (Nat.cast_nonneg _) hB
        (fun j hj => (smallMiss by1 a n j).trans (Nat.cast_le.mpr hj.le))
        (fun j _ => (longMiss bys a n j).trans (ub _))
    have t : B ≤ 2*g*H*H*J := by linarith [mul_le_mul_of_nonneg_right hJ.le hB]
    simpa [seg] using (ub 0).trans t
  have L : Tendsto (fun n => g * (H * (H * 0 + mass h 0 * ∑' k, s (k+n)^2))) atTop (𝓝 0) := by
    simpa using (((tendsto_sum_nat_add (fun k => s k ^ 2)).const_mul (mass h 0)).const_mul H).const_mul g
  obtain ⟨n,l1,l2⟩ := ((eventually_ge_atTop 1).and
    (L.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  have q := restart hh p e hg gain 0 n 0 (le_refl (0:ℝ))
    (show 0 ≤ ∑' k, s (k+n)^2 from tsum_nonneg fun _ => sq_nonneg _)
    (fun j hj => by omega) (fun j _ => tailMiss bys hs n j)
  have a : (1:ℝ) ≤ seg s 0 n := by
    simpa [z,seg] using (single_le_sum (f:=fun i => s (0+i)^2)
      (fun _ _ => sq_nonneg _) (mem_range.mpr (show 0 < n by omega)))
  exact (not_lt_of_ge (a.trans q)) l2
end Peak
