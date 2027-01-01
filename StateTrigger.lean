import Theorem2Bridge

/-! Periodic state and exact start from rest for a Schur realisation.
The input y is indexed chronologically, starting at zero. -/
noncomputable section
namespace DiscreteIQC.Converse.StateTrigger
open Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (G : Plant E) (y : Signal ℝ)

def state (x : E) : ℕ → E
  | 0 => x
  | t+1 => G.A (state x t) + y t • G.B

def boundary (p : ℕ) : E :=
  ∑ j ∈ range p, y j • (G.A ^ (p-1-j)) G.B

theorem unroll_state (x : E) (p : ℕ) :
    state G y x p = (G.A ^ p) x + boundary G y p := by
  induction p with
  | zero => simp [state,boundary]
  | succ p ih =>
    have h : G.A (boundary G y p) =
        ∑ j ∈ range p, y j • (G.A ^ (p-j)) G.B := by
      unfold boundary
      rw [map_sum]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [map_smul,show p-j = (p-1-j)+1 by omega,pow_succ',mul_apply_eq_comp]
    rw [state,ih,map_add,h,pow_succ',mul_apply_eq_comp,add_assoc]
    simp [boundary,sum_range_succ]

theorem periodic_iff (x : E) {p : ℕ} (hy : Function.Periodic y p) :
    Function.Periodic (state G y x) p ↔
      x - (G.A ^ p) x = boundary G y p := by
  constructor
  · intro h
    have e := h 0
    rw [zero_add,unroll_state,state] at e
    exact sub_eq_iff_eq_add'.mpr e.symm
  · intro h t
    induction t with
    | zero => rw [zero_add,unroll_state,state,← h,add_sub_cancel]
    | succ t ih =>
      rw [Nat.succ_add,state,state,hy t,ih]

variable [FiniteDimensional ℝ E]

theorem free_summable (hs : Schur G) (C : E →ₗ[ℝ] ℝ) (x : E) :
    Summable (fun i : ℕ => ‖C ((G.A ^ i) x)‖) := by
  let F : Plant E := {G with B := x, C := C}
  exact (summable_nat_add_iff 1).mpr (impulse_summable F hs)

private theorem along {f : ℕ → ℝ} (hf : Summable f)
    {p : ℕ} (hp : 0 < p) (i : ℕ) (e : ∀ n, f (i + n * p) = f i) :
    f i = 0 := by
  have inj : Function.Injective (fun n : ℕ => i + n*p) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel h)
  have s := hf.comp_injective inj
  rw [show f ∘ (fun n : ℕ => i+n*p) = fun _ : ℕ => f i from funext e] at s
  exact (summable_const_iff _).mp s

theorem invertible (hs : Schur G) {p : ℕ} (hp : 0 < p) :
    Function.Bijective (fun x : E => x - (G.A ^ p) x) := by
  let F : E →ₗ[ℝ] E := LinearMap.id - G.A ^ p
  change Function.Bijective F
  suffices h : Function.Injective F from ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have fix : (G.A ^ p) x = x := (sub_eq_zero.mp hx).symm
  have iter (n : ℕ) : (G.A ^ (n*p)) x = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul,pow_add,mul_apply_eq_comp,fix,ih]
  have h := along (free_summable G hs (innerSL ℝ x).toLinearMap x) hp 0
    (by intro n; simp [iter])
  simpa [real_inner_self_eq_norm_sq] using h

theorem circ (hs : Schur G) {p : ℕ} (hp : 0 < p) (hy : Function.Periodic y p) :
    ∃! x : E, Function.Periodic (state G y x) p := by
  obtain ⟨x,hx⟩ := (invertible G hs hp).2 (boundary G y p)
  exact ⟨x,(periodic_iff G y x hy).mpr hx,fun z hz =>
    (invertible G hs hp).1 (((periodic_iff G y z hy).mp hz).trans hx.symm)⟩

def drive (x : E) : Signal ℝ := fun t => G.C ((G.A ^ t) x)

theorem finite_drive (hs : Schur G) (x : E) :
    FiniteEnergy (energy ℝ) (drive G x) := by
  have h : Summable (fun t => ‖drive G x t‖) := free_summable G hs G.C x
  rw [finiteEnergy_iff]
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_ (h.mul_right (∑' i, ‖drive G x i‖))
  intro i
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (h.le_tsum i (fun j _ => norm_nonneg _)) (norm_nonneg _)

theorem trigger (hs : Schur G) {p : ℕ} (hp : 0 < p) (hy : Function.Periodic y p)
    (hne : ∃ i, y i ≠ 0) (x : E) (hx : x - (G.A ^ p) x = boundary G y p)
    {φ : ℝ → ℝ} (hφ : ∀ t, φ (G.C (state G y x t)) = y t) :
    Function.Periodic (state G y x) p ∧
    FiniteEnergy (energy ℝ) (drive G x) ∧ ¬ FiniteEnergy (energy ℝ) y ∧
    ∀ t, state G y 0 t = state G y x t - (G.A ^ t) x ∧
      drive G x t + G.C (state G y 0 t) = G.C (state G y x t) ∧
      φ (drive G x t + G.C (state G y 0 t)) = y t := by
  refine ⟨(periodic_iff G y x hy).mpr hx, finite_drive G hs x, ?_, ?_⟩
  · intro h
    obtain ⟨i,hi⟩ := hne
    have eq (n : ℕ) : y (i+n*p) = y i := by simpa using hy.nat_mul n i
    have hz := along ((finiteEnergy_iff y).mp h) hp i (by intro n; rw [eq])
    exact hi (by simpa using hz)
  · intro t
    have e : state G y 0 t = state G y x t - (G.A ^ t) x := by
      rw [unroll_state,unroll_state,map_zero,zero_add]
      abel
    have a : drive G x t + G.C (state G y 0 t) = G.C (state G y x t) := by
      rw [drive,e,map_sub]
      abel
    exact ⟨e,a,by rw [a,hφ]⟩

end DiscreteIQC.Converse.StateTrigger
