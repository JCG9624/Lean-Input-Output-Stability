import Mathlib.Tactic.LinearCombination
import Theorem2Bridge
import DiscreteKYP
import InputOutput.DiscreteTime.COPSeparation

/-! The Markov series evaluated on a real phasor pair. -/
noncomputable section
namespace DiscreteIQC.Converse.KYPLink
open OZF
open scoped InnerProductSpace
set_option maxHeartbeats 1800000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (G : Plant E)

def pair (a b : ℝ) : ℂ := ⟨a,b⟩

theorem circle (a b : ℝ) (hab : a^2+b^2=1) :
    ∃ ω : Ω, phase ω * pair a b = 1 := by
  let z := pair a b
  have hn : ‖z‖ = 1 := by
    have h : ‖z‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simpa [z,pair,pow_two] using hab
    nlinarith [norm_nonneg z]
  have e := Complex.norm_mul_exp_arg_mul_I z
  rw [hn,Complex.ofReal_one,one_mul] at e
  refine ⟨(z.arg : Ω),?_⟩
  change phase _ * z = 1
  rw [phase_exp]
  rw [show -Complex.I * (z.arg : ℂ) = -((z.arg : ℂ) * Complex.I) by ring,
    Complex.exp_neg,e,inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hn];norm_num))]

def term (ω : Ω) (x : E) (j : ℕ) : ℂ := (G.C ((G.A^j) x) : ℂ) * phase ω ^ j

theorem summ (hs : Schur G) (ω : Ω) (x : E) : Summable (term G ω x) := by
  have h := impulse_summable {G with B := x} hs
  apply Summable.of_norm
  rw [← summable_nat_add_iff 1] at h
  simpa [term,impulse,phase_norm,norm_pow] using h

def series (ω : Ω) (x : E) := ∑' j, term G ω x j

theorem step (hs : Schur G) (ω : Ω) (x : E) (u : ℝ) :
    phase ω * series G ω (nextState G x u) =
      series G ω x - G.C x + u * IO.response (impulse G) ω := by
  have h : Summable (fun j => (impulse G j : ℂ) * phase ω ^ j) := by
    apply Summable.of_norm
    simpa [norm_pow,phase_norm] using impulse_summable G hs
  unfold series IO.response
  rw [(summ G hs ω x).tsum_eq_zero_add,h.tsum_eq_zero_add]
  have t0 : term G ω x 0 = G.C x := by simp [term]
  rw [t0,add_sub_cancel_left,show impulse G 0 = 0 from rfl,Complex.ofReal_zero,
    zero_mul,zero_add,← tsum_mul_left,← tsum_mul_left,
    ← ((summable_nat_add_iff 1).mpr (summ G hs ω x)).tsum_add
      (((summable_nat_add_iff 1).mpr h).mul_left (u:ℂ))]
  apply tsum_congr
  intro j
  simp [term,impulse,nextState,pow_succ,mul_apply_eq_comp]
  ring

theorem phasor (hs : Schur G) (ω : Ω) {a b u v : ℝ} (hz : phase ω * pair a b = 1)
    {x y : E} (hx : nextState G x u = a • x - b • y)
    (hy : nextState G y v = b • x + a • y) :
    pair (G.C x) (G.C y) = IO.response (impulse G) ω * pair u v := by
  have lin (p r : E) (s t : ℝ) :
      series G ω (s • p + t • r) = s * series G ω p + t * series G ω r := by
    unfold series
    rw [← tsum_mul_left,← tsum_mul_left,
      ← ((summ G hs ω p).mul_left (s:ℂ)).tsum_add ((summ G hs ω r).mul_left (t:ℂ))]
    apply tsum_congr
    intro j
    simp [term];ring
  have h := step G hs ω x u
  have k := step G hs ω y v
  rw [hx,sub_eq_add_neg,← neg_smul,lin,Complex.ofReal_neg] at h
  rw [hy,lin] at k
  have ep (s t : ℝ) : pair s t = (s:ℂ) + t * Complex.I := by apply Complex.ext <;> simp [pair]
  rw [ep] at hz
  rw [ep,ep]
  have d : phase ω * ((a:ℂ) * series G ω x + - (b:ℂ) * series G ω y) +
      Complex.I * (phase ω * ((b:ℂ) * series G ω x + a * series G ω y)) =
      series G ω x + Complex.I * series G ω y := by
    calc
      _ = phase ω * ((a:ℂ) + b * Complex.I) * (series G ω x + Complex.I * series G ω y) := by
        ring_nf
        simp [Complex.I_sq];ring
      _ = _ := by rw [hz,one_mul]
  rw [h,k] at d
  linear_combination -d

theorem no_mode (hs : Schur G) {a b : ℝ} (hab : a^2+b^2=1) {x y : E}
    (hx : nextState G x 0 = a • x - b • y)
    (hy : nextState G y 0 = b • x + a • y) : x = 0 ∧ y = 0 := by
  obtain ⟨ω,hω⟩ := circle a b hab
  have h (z : E) : ⟪z,x⟫_ℝ = 0 ∧ ⟪z,y⟫_ℝ = 0 := by
    have t := phasor {G with C := innerₛₗ ℝ z} hs ω hω hx hy
    rw [show pair 0 0 = 0 from rfl,mul_zero] at t
    exact ⟨congrArg Complex.re t,congrArg Complex.im t⟩
  exact ⟨inner_self_eq_zero.mp (h x).1,inner_self_eq_zero.mp (h y).2⟩

end DiscreteIQC.Converse.KYPLink
