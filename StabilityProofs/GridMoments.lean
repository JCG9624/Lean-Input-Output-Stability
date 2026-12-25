import StabilityProofs.GridPlant
noncomputable section
namespace DiscreteIQC.IO.Grid
open OZF Finset Periodic Recovery
open scoped Fin.NatCast ComplexConjugate Real InnerProductSpace
set_option maxHeartbeats 1200000
variable {p N : ℕ} [NeZero p] {h : Sig}

def trail (y : Vec p) (N : ℕ) (t : Fin p) : Vec N := fun i => lag y (delays N i) t

def row (y x : Vec p) (i : Idx N) : Vec p :=
  fun t => Sum.elim (trail y N t) (trail x N t) i

variable (hh : Summable fun k => ‖h k‖) {y x : Vec p}

theorem row_ft (e : y+x = circ h hh p y) (i : Idx N) (m : Fin p) :
    ft (row y x i) m = Recovery.wave h N (grid m) i * ft y m := by
  cases i with
  | inl i =>
    change ft (lag y (delays N i)) m = _
    rw [ft_lag]
    simp [Recovery.wave,freqWindow]
  | inr i =>
    change ft (lag x (delays N i)) m = _
    have ex : x = circ h hh p y - y := by rw [← e,add_sub_cancel_left]
    rw [ft_lag,ex,ft_sub,ft_circ]
    simp [Recovery.wave,freqWindow,H]
    ring

theorem inner_factor (a b c : ℂ) :
    ⟪a*c,b*c⟫_ℝ = ‖c‖^2 * ⟪a,b⟫_ℝ := by
  simp [Complex.inner,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem entries (e : y+x = circ h hh p y) (i j : Idx N) :
    (p:ℝ) * ∑ t, ⟪row y x i t,row y x j t⟫_ℝ =
    ∑ m, ‖ft y m‖^2 * ⟪Recovery.wave h N (grid m) i,Recovery.wave h N (grid m) j⟫_ℝ := by
  rw [← parse]
  simp only [row_ft hh e,inner_factor]

theorem power (y : Vec p) : ∑ m, ‖ft y m‖^2 = (p:ℝ)*sq y := by
  simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,sq] using parse y y

omit [NeZero p] in
theorem rearrange {α β : Type} [Fintype α] [Fintype β]
    (f : α → β → β → ℝ) :
    ∑ a, ∑ i, ∑ j, f a i j = ∑ i, ∑ j, ∑ a, f a i j := by
  rw [sum_comm]
  apply sum_congr rfl
  intros
  rw [sum_comm]

theorem stationary (e : y+x = circ h hh p y) (M : Block N) :
    (p:ℝ) * ∑ t, full M (trail y N t) (trail x N t) =
    ∑ m, ‖ft y m‖^2 * density M (Recovery.wave h N (grid m)) := by
  simp only [full,quad_sum,density,mul_sum]
  rw [rearrange, rearrange (α:=Fin p) (β:=Idx N) (fun m i j =>
    ‖ft y m‖^2 * (M i j * ⟪Recovery.wave h N (grid m) i,Recovery.wave h N (grid m) j⟫_ℝ))]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have z := congrArg (fun a : ℝ => M i j * a) (entries hh e i j)
  simp only [mul_sum,row] at z
  simpa only [mul_left_comm] using z

theorem valid_trail (g : K y x) (N : ℕ) (t : Fin p) : K (trail y N t) (trail x N t) := by
  intro i j
  let f : Fin (N+1) → Fin (p+1) :=
    Fin.cases 0 (fun i => (t - (delays N i : Fin p)).succ)
  have a (v : Vec p) (i : Fin (N+1)) : anchor (trail v N t) i = anchor v (f i) := by
    cases i using Fin.cases <;> simp [f,trail,lag]
  rw [a,a,a,a]
  exact g _ _

omit [NeZero p] in
theorem scale_full (M : Block N) (y x : Vec N) (c : ℝ) :
    full M (c • y) (c • x) = c^2 * full M y x := by
  have e : Sum.elim (c • y) (c • x) = c • Sum.elim y x := by
    funext i;cases i <;> rfl
  simp only [full,e,quad_sum,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp
  ring
end DiscreteIQC.IO.Grid
