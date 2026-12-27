import StabilityProofs.Theorem6
noncomputable section
namespace DiscreteIQC.IO.Startup
open OZF Periodic Recovery Finset Filter
open scoped Fin.NatCast Topology
set_option maxHeartbeats 1200000
variable {A B h r : Sig} {a b p : ℕ}

/-- Coefficients are indexed by nonnegative powers of the delay q. -/
def PolynomialAtMost (A : Sig) (a : ℕ) := ∀ j, a < j → A j = 0

def impulse : Sig := fun j => if j = 0 then 1 else 0

/-- H = -B/A. The inverse kernel r of A has finite energy.
The convolution identities are coefficient identities, verified at each lag. -/
structure Plant (A B h r : Sig) (a b : ℕ) : Prop where
  degA : PolynomialAtMost A a
  degB : PolynomialAtMost B b
  normalized : A 0 = 1
  strict : B 0 = 0
  plant : conv A h = -B
  inverse : conv A r = impulse
  inverse_energy : FiniteEnergy (energy ℝ) r

theorem Plant.hzero (P : Plant A B h r a b) : h 0 = 0 := by
  have e := congrFun P.plant 0
  simpa [conv_eval,P.normalized,P.strict] using e

theorem impulse_action (v : Sig) : conv impulse v = v := by
  ext n
  simp [conv_eval,impulse]

theorem exchange (u v : Sig) : conv u v = conv v u := by
  ext n
  rw [conv_eval,conv_eval,← sum_range_reflect (fun j => v j * u (n-j))]
  apply sum_congr rfl
  intro j hj
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  simp [Nat.sub_sub_self le,mul_comm]

theorem expand (ha : PolynomialAtMost A a) (v : Sig) :
    conv A v = ∑ j ∈ range (a+1), A j • shift ℝ j v := by
  ext n
  rw [conv_eval]
  simp only [Signal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let g := fun j => A j * shift ℝ j v n
  change _ = ∑ j ∈ range (a+1), g j
  trans ∑ j ∈ range (n+1), g j
  · exact sum_congr rfl fun j hj => by
      simp [g,shift_apply,Nat.le_of_lt_succ (mem_range.mp hj)]
  have e (i : ℕ) (t : i ∉ range (n+1)) : g i = 0 := by
    simp [g,shift_apply,show ¬ i ≤ n by simp at t;omega]
  have f (i : ℕ) (t : i ∉ range (a+1)) : g i = 0 := by
    simp [g,ha i (by simp at t;omega)]
  trans ∑' j, g j
  · exact (tsum_eq_sum e).symm
  exact tsum_eq_sum f

theorem cascade (ha : PolynomialAtMost A a) (u v : Sig) :
    conv A (conv u v) = conv (conv A u) v := by
  rw [exchange (conv A u) v,expand ha u,map_sum,expand ha (conv u v)]
  apply sum_congr rfl
  intro j _
  rw [map_smul,commute,exchange v u]

theorem filter_inverse (P : Plant A B h r a b) (v : Sig) :
    conv r (conv A v) = v := by
  rw [expand P.degA v,map_sum]
  calc
    _ = ∑ j ∈ range (a+1), A j • shift ℝ j (conv r v) := by
      apply sum_congr rfl
      intro j _
      rw [map_smul,commute]
    _ = v := by rw [← expand P.degA,cascade P.degA,P.inverse,impulse_action]

/-- Only the energy of the inverse impulse response is needed for a finite pulse. -/
theorem filtered_finite (P : Plant A B h r a b) {f : Sig} {m : ℕ} (stop : Ends f m) :
    FiniteEnergy (energy ℝ) (conv r f) := by
  have sf : Summable fun j => ‖f j‖ := by
    refine summable_of_ne_finset_zero (s := range m) ?_
    intro j hj
    rw [stop j (by simpa using hj),norm_zero]
  rw [exchange]
  exact (conv_gain f sf).maps_finite P.inverse_energy

/-- Build the signed plant kernel from the denominator inverse and numerator. -/
theorem from_inverse (da : PolynomialAtMost A a) (db : PolynomialAtMost B b)
    (na : A 0 = 1) (sb : B 0 = 0) (ir : conv A r = impulse)
    (er : FiniteEnergy (energy ℝ) r) : Plant A B (-(conv r B)) r a b := by
  refine ⟨da,db,na,sb,?_,ir,er⟩
  rw [map_neg,cascade da,ir,impulse_action]

theorem inverse_energy_of_stable (hr : ∀ u, FiniteEnergy (energy ℝ) u →
    FiniteEnergy (energy ℝ) (conv r u)) : FiniteEnergy (energy ℝ) r := by
  have stop : Ends impulse 1 := by
    intro j hj
    simp [impulse,show j ≠ 0 by omega]
  have hi := hr impulse ⟨_,eend stop⟩
  rwa [exchange,impulse_action] at hi

variable [NeZero p]

/-- Polynomial in the cyclic delay S acting on a period vector. -/
def cyclic (A : Sig) (a : ℕ) (v : Vec p) : Vec p :=
  fun i => ∑ j ∈ range (a+1), A j * v (i - (j : Fin p))

def rep (v : Vec p) : Sig := fun n => v (n : Fin p)

theorem after_memory (ha : PolynomialAtMost A a) (v : Vec p) {n : ℕ} (hn : a ≤ n) :
    conv A (rep v) n = rep (cyclic A a v) n := by
  rw [expand ha]
  simp only [Signal,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  unfold rep cyclic
  apply sum_congr rfl
  intro j hj
  have le := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hn
  have eq : ((n-j : ℕ) : Fin p) = (n:Fin p) - (j:Fin p) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← Nat.cast_add,Nat.sub_add_cancel le]
  simp [shift_apply,le,eq]

end DiscreteIQC.IO.Startup
