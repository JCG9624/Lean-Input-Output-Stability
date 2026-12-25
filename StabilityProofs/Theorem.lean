import StabilityProofs.OrderDual
noncomputable section
namespace Multi
open DiscreteIQC.OZF Finset
variable {n : ℕ}

def diff (π : Order n) : Vec (n+1) →ₗ[ℝ] Vec n where
  toFun v i := v (π i.succ) - v (π i.castSucc)
  map_add' v w := by ext; simp;ring
  map_smul' a v := by ext; simp [mul_sub]

def build (π : Order n) : Vec n →ₗ[ℝ] Vec (n+1) where
  toFun w j := acc w (π.symm j)
  map_add' v w := by ext; simp [acc,mul_add,sum_add_distrib]
  map_smul' a v := by ext; simp [acc,mul_left_comm,mul_sum]

theorem rightInv (π : Order n) (w : Vec n) : diff π (build π w) = w := by
  funext i
  change acc w (π.symm (π i.succ)) - acc w (π.symm (π i.castSucc)) = w i
  simp [acc_step]

theorem leftInv (π : Order n) (y : Vec (n+1)) :
    build π (diff π y) = y-y (π 0) • (1:Vec (n+1)) := by
  have e (i) : acc (diff π y) i = y (π i)-y (π 0) := by
    induction i using Fin.induction with
    | zero => simp [acc,step]
    | succ i ih =>
      rw [acc_step,ih]
      change _ + (y (π i.succ) - y (π i.castSucc)) = _
      ring
  funext i
  change acc _ (π.symm i) = _
  simp [e]

def game (C : Vec (n+1) →ₗ[ℝ] Vec (n+1)) (a : ℝ) (π : Order n) :=
  (diff π).comp ((residual C a).comp (build π))

theorem varying {w : Vec (n+1)} (π : Order n) :
    Vary w ↔ diff π w ≠ 0 := by
  constructor
  · rintro ⟨i,j,h⟩ e
    have u := leftInv π w
    rw [e,map_zero] at u
    have p := congrFun u i; have q := congrFun u j
    simp only [Pi.zero_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply] at p q
    exact h (by linarith)
  intro e
  by_contra hv
  unfold Vary at hv
  push Not at hv
  exact e (funext fun i => sub_eq_zero.mpr (hv _ _))

variable {C : Vec (n+1) →ₗ[ℝ] Vec (n+1)} {a g : ℝ}

theorem game_diff (hg : dc C g) (π : Order n) (a : ℝ) (y : Vec (n+1)) :
    game C a π (diff π y) = diff π (residual C a y) := by
  change diff π (residual C a (build π (diff π y))) = _
  rw [leftInv,map_sub,map_smul,map_sub,map_smul]
  have z : diff π (residual C a 1) = 0 := by
    funext i
    change residual C a 1 _ - residual C a 1 _ = 0
    unfold dc at hg
    simp [res,hg]
  rw [z,smul_zero,sub_zero]

theorem cycle_iff (hg : dc C g) (ha : 0 < a) (l : g < a) :
    Orbit C a⁻¹ ↔ ∃ π : Order n, Primal (game C a π) := by
  constructor
  · rintro ⟨φ,y,hφ,hy,e⟩
    let π := Tuple.sort (C y)
    have b (i : Fin n) : 0 ≤ diff π y i ∧ 0 ≤ diff π (residual C a y) i := by
      have m : C y (π i.castSucc) ≤ C y (π i.succ) :=
        Tuple.monotone_sort (C y) Fin.castSucc_lt_succ.le
      obtain ⟨u,v⟩ := hφ.2 _ _ m
      rw [e,e] at u v
      rw [inv_mul_eq_div,le_div_iff₀ ha] at v
      refine ⟨sub_nonneg.mpr u,?_⟩
      change 0 ≤ residual C a y (π i.succ) - residual C a y (π i.castSucc)
      rw [res,res];linarith
    let t := ∑ i, diff π y i
    have ht : 0 < t := by
      apply sum_pos' (fun i _ => (b i).1)
      by_contra! bad
      exact (varying π).mp hy (funext fun i => le_antisymm (bad i (mem_univ i)) (b i).1)
    refine ⟨π,t⁻¹ • diff π y,⟨fun i => mul_nonneg (inv_pos.mpr ht).le (b i).1,?_⟩,?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
      exact inv_mul_cancel₀ ht.ne'
    rw [map_smul,game_diff hg]
    exact fun i => mul_nonneg (inv_pos.mpr ht).le (b i).2
  rintro ⟨π,w,⟨hw,sum⟩,b⟩
  have m : Monotone (build π w ∘ π) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    apply sub_nonneg.mp
    exact (show 0 ≤ diff π (build π w) i by rw [rightInv]; exact hw i)
  have r : Monotone (residual C a (build π w) ∘ π) :=
    Fin.monotone_iff_le_succ.mpr fun i => sub_nonneg.mp (b i)
  apply shift hg ha l (build π w)
  · rw [varying π,rightInv]
    intro z; simp [z] at sum
  intro i j
  rcases le_total (π.symm i) (π.symm j) with h|h
  · left;simpa using And.intro (m h) (r h)
  right;simpa using And.intro (m h) (r h)

theorem duality [Nonempty (Fin n)] (hg : dc C g) (ha : 0 < a) (l : g < a) :
    ¬ Orbit C a⁻¹ ↔ ∀ π : Order n, Dual (game C a π) := by
  rw [cycle_iff hg ha l,not_exists]
  exact forall_congr' fun _ => alternative _
end Multi
