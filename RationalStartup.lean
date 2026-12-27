import StartupCircle
noncomputable section
namespace DiscreteIQC.IO.Startup
open OZF Periodic Recovery Finset Filter
open scoped Fin.NatCast Topology
set_option maxHeartbeats 1200000
variable {A B h r : Sig} {a b p : ℕ} {φ : ℝ → ℝ}

theorem zero_state (hz : h 0 = 0) {s d : Sig} (e : s = d + conv h (φ ∘ s)) :
    solve h φ 1 d = s := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [solve_eq h hz,one_mul,past h hz φ n _ s ih]
    exact (congrFun e n).symm

theorem filter_plant (P : Plant A B h r a b) (v : Sig) :
    conv A (conv h v) = -conv B v := by
  rw [cascade P.degA,P.plant]
  ext n
  simp [conv_eval,sum_neg_distrib]

variable [NeZero p]

/-- The external d port receives the filtered pulse, not f itself. -/
def input (A B r : Sig) (s y : Vec p) := conv r (pulse A B s y)

theorem startup_identity (P : Plant A B h r a b) (s y : Vec p) :
    input A B r s y = rep s - conv h (rep y) := by
  have e : pulse A B s y = conv A (rep s - conv h (rep y)) := by
    rw [map_sub,filter_plant P,sub_neg_eq_add,pulse]
  rw [input,e,filter_inverse P]

theorem denominator (P : Plant A B h r a b) (s y : Vec p) :
    conv A (input A B r s y) = pulse A B s y := by
  rw [input,cascade P.degA,P.inverse,impulse_action]

theorem trajectory (P : Plant A B h r a b) {s y : Vec p}
    (samples : ∀ i, φ (s i) = y i) :
    solve h φ 1 (input A B r s y) = rep s ∧
    φ ∘ solve h φ 1 (input A B r s y) = rep y := by
  have graph : φ ∘ rep s = rep y := funext fun n => samples (n:Fin p)
  have e : solve h φ 1 (input A B r s y) = rep s := by
    apply zero_state P.hzero
    rw [graph,startup_identity P,sub_add_cancel]
  exact ⟨e,by rw [e,graph]⟩

/-- Equation (24), directly from the polynomial equations on the period.
No assumption on the length of the period relative to either degree. -/
theorem startup (P : Plant A B h r a b) {s y : Vec p}
    (cyc : cyclic A a s + cyclic B b y = 0)
    (nz : y ≠ 0) (samples : ∀ i, φ (s i) = y i) :
    let f := pulse A B s y
    let d := conv r f
    Ends f (max a b) ∧ conv A d = f ∧ FiniteEnergy (energy ℝ) d ∧
    solve h φ 1 d = rep s ∧ φ ∘ solve h φ 1 d = rep y ∧
    ¬ FiniteEnergy (energy ℝ) (φ ∘ solve h φ 1 d) := by
  intro f d
  have stop := finite_pulse P.degA P.degB cyc
  obtain ⟨hs,hy⟩ := trajectory P samples
  refine ⟨stop,denominator P s y,filtered_finite P stop,hs,hy,?_⟩
  change ¬ FiniteEnergy (energy ℝ) (φ ∘ solve h φ 1 (input A B r s y))
  rw [hy]
  exact infinite_repeat nz

/-- The circular polynomial equation has exactly the solution C_p y.
A periodic homogeneous solution would be both square summable and periodic. -/
theorem circular_iff (P : Plant A B h r a b) (hh : Summable fun j => ‖h j‖)
    (s y : Vec p) :
    cyclic A a s + cyclic B b y = 0 ↔ s = circ h hh p y := by
  constructor
  · intro e
    let w := s - circ h hh p y
    have z : cyclic A a w = 0 := by
      have g := circular_equation P hh y
      ext i
      have e1 := congrFun e i
      have e2 := congrFun g i
      simp only [Pi.add_apply,Pi.zero_apply] at e1 e2
      simp only [w,cyclic,Pi.sub_apply,mul_sub,sum_sub_distrib,Pi.zero_apply]
      change cyclic A a s i - cyclic A a (circ h hh p y) i = 0
      linarith
    by_contra ne
    apply infinite_repeat (show w ≠ 0 from sub_ne_zero.mpr ne)
    have stop : Ends (conv A (rep w)) a := by
      intro n hn
      rw [after_memory P.degA w hn,z];rfl
    have u := filtered_finite P stop
    rwa [filter_inverse P] at u
  rintro rfl
  exact circular_equation P hh y

theorem grid_startup (P : Plant A B h r a b) (hh : Summable fun j => ‖h j‖)
    {k : ℝ} (hk : 0 < k) (cp : Grid.Supported (k • h) p p) :
    ∃ (φ : ℝ → ℝ) (s y : Vec p), Grid.Admissible k φ ∧ y ≠ 0 ∧
      s = circ h hh p y ∧ (∀ i, φ (s i) = y i) ∧
      let f := pulse A B s y
      let d := conv r f
      Ends f (max a b) ∧ conv A d = f ∧ FiniteEnergy (energy ℝ) d ∧
      solve h φ 1 d = rep s ∧ φ ∘ solve h φ 1 d = rep y ∧
      ¬ FiniteEnergy (energy ℝ) (φ ∘ solve h φ 1 d) := by
  obtain ⟨φ,y,adm,pos,samples⟩ := (Grid.theorem6 hh hk).mp cp
  have nz := (Grid.positive_sq y).mp pos
  exact ⟨φ,_,y,adm,nz,rfl,samples,startup P (circular_equation P hh y) nz samples⟩
end DiscreteIQC.IO.Startup
