import StabilityProofs.Peak.Ports
noncomputable section
namespace Peak
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset Filter
open scoped Topology
set_option maxHeartbeats 1500000
variable {h s y : Sig}
/-- A solution exists on all right-sided inputs. -/
theorem total (hz : h 0 = 0) (φ : ℝ → ℝ) (u v : Sig) : ∃ x s, Loop h φ u v x s := by
  let d := v + conv h u
  let s := solve h φ 1 d
  refine ⟨u+φ ∘ s,s,rfl,?_⟩
  rw [map_add,← add_assoc]
  funext t
  have e := solve_eq h hz φ 1 d t
  rw [one_mul] at e
  exact e

/-- Equal inputs through time n force equal internal signals through time n. -/
theorem causal (hz : h 0 = 0) {φ : ℝ → ℝ} {u v x u' v' x' s' : Sig}
    (p : Loop h φ u v x s) (q : Loop h φ u' v' x' s') (n : ℕ)
    (e : ∀ i ≤ n, u i = u' i ∧ v i = v' i) : x n = x' n ∧ s n = s' n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have c : conv h x n = conv h x' n := by
      rw [conv_eval,conv_eval]
      apply sum_congr rfl
      intro j hj
      by_cases z : j = 0
      · simp [z,hz]
      have := mem_range.mp hj
      rw [(ih (n-j) (by omega) (fun i hi => e i (by omega))).1]
    have l : s n = s' n := by
      rw [p.2,q.2,Pi.add_apply,Pi.add_apply,(e n le_rfl).2,c]
    exact ⟨by rw [p.1,q.1,Pi.add_apply,Pi.add_apply,(e n le_rfl).1,
      Function.comp_apply,Function.comp_apply,l],l⟩

def UniformOffset (h : Sig) (κ : ℝ) :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ φ, Allowed κ φ → ∃ β : ℝ, 0 ≤ β ∧
    ∀ u v x s, Loop h φ u v x s → ∀ n,
    Real.sqrt (E x n + E s n) ≤ γ * Real.sqrt (E u n + E v n) + β

theorem offset_iff {κ : ℝ} (hk : 0 < κ) (hz : h 0 = 0) (hh : Summable fun j => ‖h j‖) :
    UniformOffset h κ ↔ ∃ N, ¬ Window (κ • h) N := by
  have nn (x s : Sig) (n) := add_nonneg (enn x n) (enn s n)
  constructor
  · rintro ⟨g,hg,p⟩
    apply (twoPort_iff hk hz hh true).mp
    refine ⟨2*g^2,by positivity,fun φ ha => ?_⟩
    obtain ⟨b,hb,q⟩ := p φ ha
    refine ⟨2*b^2,by positivity,by simp,fun u v x s w n => ?_⟩
    have a := q u v x s w n
    have t := pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2
    rw [Real.sq_sqrt (nn _ _ _)] at t
    have f := sq_nonneg (g*Real.sqrt (E u n+E v n) - b)
    have z := congrArg (g^2 * ·) (Real.sq_sqrt (nn u v n))
    linarith only [t,f,z]
  intro w
  obtain ⟨g,hg,p⟩ := (twoPort_iff hk hz hh false).mpr w
  refine ⟨Real.sqrt g,by positivity,fun φ ha => ?_⟩
  obtain ⟨b,_,z,q⟩ := p φ ha
  refine ⟨0,le_rfl,fun u v x s l n => ?_⟩
  have a := q u v x s l n
  rw [z rfl,add_zero] at a
  rw [add_zero,← Real.sqrt_mul hg.le]
  exact Real.sqrt_le_sqrt a
end Peak
