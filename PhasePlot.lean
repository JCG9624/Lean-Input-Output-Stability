import ScalarPhase

/-! The equivalent phase plot in the negative feedback convention.
Here L = kF. Taking real parts recovers the full COP inequality. -/
noncomputable section
namespace DiscreteIQC.PhasePlot
open Real Phase52

def plot (k a : ℝ) (b : ℂ) (c : ℝ) (L : ℂ) : ℂ :=
  b*L - ((k/2*a : ℝ) : ℂ) - ((c/(2*k)*‖L‖^2 : ℝ) : ℂ)

theorem translation (k a : ℝ) (b : ℂ) (c : ℝ) (F : ℂ) (hk : 0 < k) :
    (plot k a b c (k*F)).re = -(k/2)*Phase52.Q a b c F := by
  rw [plot,Complex.sub_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,
    show b*((k:ℂ)*F) = k*(b*F) by ring,Complex.re_ofReal_mul,Phase52.Q]
  field_simp
  ring

theorem fixed_phase (k a : ℝ) (b : ℂ) (c : ℝ) (F : ℂ) (hk : 0 < k) :
    Phase52.Q a b c F < 0 ↔ plot k a b c (k*F) ≠ 0 ∧
      |(plot k a b c (k*F)).arg| < π/2 := by
  rw [Complex.abs_arg_lt_pi_div_two_iff,translation k a b c F hk]
  constructor
  · intro h
    have hp := mul_pos_of_neg_of_neg (neg_neg_of_pos (half_pos hk)) h
    exact ⟨fun e => by
      rw [← translation k a b c F hk,e,Complex.zero_re] at hp
      exact (lt_irrefl _ hp),Or.inl hp⟩
  · rintro ⟨hn,ha⟩
    exact neg_of_mul_pos_right (ha.resolve_right hn) (by linarith)

theorem uniform {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {q : X → ℝ} {r : X → ℂ} (hc : Continuous q)
    (hr : ∀ x, q x < 0 ↔ r x ≠ 0 ∧ |(r x).arg| < π/2) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ x, q x ≤ -ε) ↔ ∀ x, r x ≠ 0 ∧ |(r x).arg| < π/2 := by
  constructor
  · rintro ⟨ε,he,h⟩ x
    exact (hr x).mp (lt_of_le_of_lt (h x) (neg_neg_of_pos he))
  · intro h
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
    exact ⟨-q x,neg_pos.mpr ((hr x).mpr (h x)),fun y => by
      rw [neg_neg]; exact hx (Set.mem_univ y)⟩

end DiscreteIQC.PhasePlot
