import StabilityProofs.SharpPrefix
noncomputable section
namespace DiscreteIQC.IO.Gap
open OZF Periodic Recovery Finset Filter
open scoped Topology
set_option maxHeartbeats 1400000
variable {h : Sig} (hh : Summable fun j => ‖h j‖) {p : ℕ}  {c r : ℝ}

variable (A : Vec p →ₗ[ℝ] Vec p)

def values : Set ℝ := {t | ∃ y x : Vec p, K y x ∧ sq y = 1 ∧ Real.sqrt (sq (y+x-A y)) = t}
def rho := sInf (values A)

lemma sq0 (y : Vec p) : 0 ≤ sq y := sum_nonneg fun _ _ => sq_nonneg _
lemma coord (y : Vec p) : ‖y‖ ≤ Real.sqrt (sq y) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f:=fun i => (y i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ _))

lemma attained [NeZero p] : IsLeast (values A) (rho A) := by
  let E : Set (Vec p × Vec p) := {z | sq z.1 = 1 ∧ K z.1 (z.2 + A z.1 - z.1)}
  have ca := A.continuous_of_finiteDimensional
  have anc (i : Fin (p+1)) : Continuous (fun x : Vec p => anchor x i) := by
    cases i using Fin.cases
    · simp only [anchor_zero]; exact continuous_const
    · simp only [anchor_succ]; exact continuous_apply _
  have cl : IsClosed E := by
    change IsClosed ({z : Vec p × Vec p | sq z.1 = 1} ∩ {z | K z.1 (z.2 + A z.1 - z.1)})
    apply IsClosed.inter
    · exact isClosed_eq (by unfold sq; fun_prop) continuous_const
    · unfold K; rw [Set.ofPred_forall]; apply isClosed_iInter; intro i
      rw [Set.ofPred_forall]; apply isClosed_iInter; intro j
      apply isClosed_le continuous_const
      have b := ((continuous_snd.add (ca.comp continuous_fst)).sub continuous_fst :
        Continuous (fun z : Vec p × Vec p => z.2 + A z.1 - z.1))
      exact ((anc i |>.comp continuous_fst).sub (anc j |>.comp continuous_fst)).mul
        (((anc i).comp b).sub ((anc j).comp b))
  let y : Vec p := Pi.single 0 1
  have hy : sq y = 1 := by simp [sq,y,Pi.single_apply,ite_pow]
  let R := 1 + Real.sqrt (sq (y - A y))
  have ball (v d : Vec p) (e : sq v = 1) (l : Real.sqrt (sq d) ≤ R) :
      (v,d) ∈ Metric.closedBall (0 : Vec p × Vec p) R := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    apply max_le ((coord v).trans _) ((coord d).trans l)
    rw [e,Real.sqrt_one]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have ne : (Metric.closedBall (0 : Vec p × Vec p) R ∩ E).Nonempty := by
    refine ⟨(y,y-A y),ball _ _ hy (le_add_of_nonneg_left zero_le_one),hy,?_⟩
    change K y (y-A y+A y-y)
    rw [sub_add_cancel,sub_self]
    have z (i : Fin (p+1)) : anchor (0 : Vec p) i = 0 := by cases i using Fin.cases <;> simp
    simp [K,z]
  obtain ⟨⟨v,d⟩,⟨mb,ev,g⟩,m⟩ := ((isCompact_closedBall _ _).inter_right cl).exists_isMinOn
    ne (f:=fun z => Real.sqrt (sq z.2)) (by unfold sq; fun_prop)
  have best : IsLeast (values A) (Real.sqrt (sq d)) := by
    refine ⟨⟨v,d+A v-v,g,ev,?_⟩,?_⟩
    · rw [show v+(d+A v-v)-A v = d by abel]
    · rintro _ ⟨u,x,l,e,rfl⟩
      have lim : Real.sqrt (sq d) ≤ R :=
        (m (show (y,y-A y) ∈ _ from by
          refine ⟨ball _ _ hy (le_add_of_nonneg_left zero_le_one),hy,?_⟩
          change K y (y-A y+A y-y)
          rw [sub_add_cancel,sub_self]
          have z (i : Fin (p+1)) : anchor (0 : Vec p) i = 0 := by cases i using Fin.cases <;> simp
          simp [K,z])).trans (le_add_of_nonneg_left zero_le_one)
      by_cases b : Real.sqrt (sq (u+x-A u)) ≤ R
      · apply m (a:=(u,u+x-A u))
        refine ⟨ball _ _ e b,e,?_⟩
        change K u (u+x-A u+A u-u)
        rwa [sub_add_cancel,add_sub_cancel_left]
      exact lim.trans (le_of_not_ge b)
  unfold rho
  rw [best.csInf_eq]
  exact best
end DiscreteIQC.IO.Gap
