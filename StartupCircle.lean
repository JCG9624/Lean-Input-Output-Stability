import StartupAlgebra
noncomputable section
namespace DiscreteIQC.IO.Startup
open OZF Periodic Recovery Finset Filter
open scoped Fin.NatCast Topology
set_option maxHeartbeats 1200000
variable {A B h r : Sig} {a b p : ℕ} [NeZero p]

def folded (u : Sig) (v : Vec p) (i : Fin p) :=
  ∑' n, u n * v (i - (n:Fin p))

theorem folded_poly (ha : PolynomialAtMost A a) (v : Vec p) (i : Fin p) :
    folded A v i = cyclic A a v i := by
  apply tsum_eq_sum
  intro j hj
  rw [ha j (by simp at hj;omega),zero_mul]

theorem lag_series (hh : Summable fun j => ‖h j‖) (v : Vec p) (i : Fin p) (j : ℕ) :
    Summable (fun n => shift ℝ j h n * v (i - (n:Fin p))) ∧
    folded (shift ℝ j h) v i = circ h hh p v (i - (j:Fin p)) := by
  let f := fun n : ℕ => shift ℝ j h n * v (i - (n:Fin p))
  have e (n : ℕ) : f (n+j) = h n * v (i - (j:Fin p) - (n:Fin p)) := by
    simp only [f,shift_apply,Nat.le_add_left,ite_true,Nat.add_sub_cancel]
    rw [Nat.add_comm n j,Nat.cast_add,sub_add_eq_sub_sub]
  have s : Summable f := by
    apply (summable_nat_add_iff j).mp
    simp only [e]
    exact series h hh _ (bound v) (fun _ => bd v _)
  refine ⟨s,?_⟩
  change (∑' n, f n) = _
  rw [← s.sum_add_tsum_nat_add j,show ∑ n ∈ range j, f n = 0 by
    exact sum_eq_zero fun n hn => by simp [f,shift_apply,not_le.mpr (mem_range.mp hn)],zero_add]
  exact tsum_congr e

theorem fold_cascade (ha : PolynomialAtMost A a) (hh : Summable fun j => ‖h j‖)
    (v : Vec p) (i : Fin p) :
    folded (conv A h) v i = cyclic A a (circ h hh p v) i := by
  let f := fun j n : ℕ => A j * (shift ℝ j h n * v (i-(n:Fin p)))
  have hf (j) (_ : j ∈ range (a+1)) : Summable (f j) :=
    (lag_series hh v i j).1.mul_left _
  unfold folded
  rw [expand ha h]
  trans ∑' n, ∑ j ∈ range (a+1), f j n
  · apply tsum_congr
    intro n
    simp only [Signal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc,f]
  rw [Summable.tsum_finsetSum hf]
  apply sum_congr rfl
  intro j _
  unfold f
  rw [tsum_mul_left]
  exact congrArg (fun x => A j * x) (lag_series hh v i j).2

theorem circular_equation (P : Plant A B h r a b) (hh : Summable fun j => ‖h j‖)
    (v : Vec p) :
    cyclic A a (circ h hh p v) + cyclic B b v = 0 := by
  ext i
  rw [Pi.add_apply,← fold_cascade P.degA hh,P.plant,← folded_poly P.degB]
  simp [folded,tsum_neg]

/-- A zero-state finite forcing, with the sign convention H = -G. -/
def pulse (A B : Sig) (s y : Vec p) := conv A (rep s) + conv B (rep y)

theorem finite_pulse (ha : PolynomialAtMost A a) (hb : PolynomialAtMost B b)
    {s y : Vec p} (e : cyclic A a s + cyclic B b y = 0) :
    Ends (pulse A B s y) (max a b) := by
  intro n hn
  obtain ⟨l,u⟩ := max_le_iff.mp hn
  rw [pulse,Pi.add_apply,after_memory ha s l,after_memory hb y u]
  exact congrFun e (n:Fin p)

theorem infinite_repeat {v : Vec p} (nz : v ≠ 0) :
    ¬ FiniteEnergy (energy ℝ) (rep v) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  change v i ≠ 0 at hi
  rintro ⟨B,t⟩
  have low (m : ℕ) : (m:ℝ)*v i ^ 2 ≤ E (rep v) (m*p) := by
    induction m with
    | zero => simp [esq]
    | succ m ih =>
      rw [esq] at ih ⊢
      rw [Nat.succ_mul,sum_range_add,Nat.cast_succ,add_mul,one_mul]
      apply add_le_add ih
      have w := single_le_sum (f:=fun j => (rep v (m*p+j))^2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr i.isLt)
      have z : rep v (m*p+i.val) = v i := by
        unfold rep
        congr 1
        apply Fin.ext
        rw [Fin.val_natCast,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt]
      rwa [z] at w
  obtain ⟨m,hm⟩ := exists_nat_gt (B / v i ^ 2)
  exact (not_lt_of_ge ((low m).trans (t _))) ((div_lt_iff₀ (sq_pos_of_ne_zero hi)).mp hm)
end DiscreteIQC.IO.Startup
