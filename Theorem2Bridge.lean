import Markov

/-! Link the two exact COP tests without postulating summability of the Markov parameters. -/
noncomputable section
namespace DiscreteIQC.Converse
open Filter
set_option maxHeartbeats 1800000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (G : Plant E) {h : ℕ → ℝ} {k : ℝ}

theorem impulse_summable (hs : Schur G) : Summable fun j => ‖impulse G j‖ := by
  obtain ⟨m,d,L,st⟩ := adapted G hs
  let T := liftState G m
  let v := fun j : ℕ => T ((G.A ^ j) G.B)
  have hd := st.1
  let r := Real.sqrt (d / (d+1))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = d / (d+1) := Real.sq_sqrt (by positivity)
  have hr1 : r < 1 := by
    have a : d/(d+1) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    nlinarith
  have decay (j : ℕ) : ‖v (j+1)‖ ≤ r*‖v j‖ := by
    have t := st.2.2 (v j) 0 0
    have e : nextState (changeBasis G T) (v j) 0 + 0 = v (j+1) := by
      simp [v,changeBasis,nextState,pow_succ',mul_apply_eq_comp]
    rw [e] at t
    have a : (d+1)*‖v (j+1)‖^2 ≤ d*‖v j‖^2 := by
      simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at t
      have c := sq_nonneg ((changeBasis G T).C (v j))
      have u : ‖v (j+1)‖^2 ≤ ‖v j‖^2 := by
        apply le_of_mul_le_mul_left _ hd
        linarith only [t,c,sq_nonneg ‖v j‖]
      linarith only [t,c,u]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hr2,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  have sv : Summable fun j => ‖v j‖ := by
    apply summable_of_ratio_norm_eventually_le hr1
    exact Eventually.of_forall fun j => by simpa using decay j
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (sv.mul_left ‖G.C.toContinuousLinearMap‖)
  intro j
  exact (G.C.toContinuousLinearMap.le_opNorm ((G.A ^ j) G.B)).trans
    (mul_le_mul_of_nonneg_left (le_of_sq_le_sq (lift_lower G m _) (norm_nonneg _)) (norm_nonneg _))

theorem theorem2_link (hs : Schur G) (hk : 0 < k) (b : G.b = 1/k)
    (h0 : h 0 = 0) (hm : ∀ j : ℕ, h (j+1) = G.C ((G.A ^ j) G.B)) :
    (IO.Physical h k ↔ Robust G) ∧
    (IO.Physical h k ↔ IO.Test (k • h)) ∧
    ∀ strict : Bool, (IO.Test (k • h) ↔ LMI.Test G strict) := by
  have a := physical_iff_robust G b h0 hm
  have s : Summable fun j => ‖h j‖ := by rw [impulse_eq G h0 hm]; exact impulse_summable G hs
  have t := IO.physical_iff h hk h0 s
  exact ⟨a,t,fun strict => t.symm.trans (a.trans (LMI.andrey_iff G hs strict))⟩

/-- Canonical form. The plant alone fixes the signed impulse response
and k = 1/b. No impulse identity or summability premise is needed. -/
theorem theorem2 (hs : Schur G) :
    (IO.Physical (impulse G) G.b⁻¹ ↔ Robust G) ∧
    (IO.Physical (impulse G) G.b⁻¹ ↔ IO.Test (G.b⁻¹ • impulse G)) ∧
    ∀ strict : Bool, (IO.Test (G.b⁻¹ • impulse G) ↔ LMI.Test G strict) :=
  theorem2_link G hs (inv_pos.mpr G.pos) (by simp) rfl (fun _ => rfl)

end DiscreteIQC.Converse
