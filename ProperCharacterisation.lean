import ProperCOP
import DelayReversal
import AndreyKYP

/-! Absolute stability, the pointwise test on the entire circle in delay order,
and the positive definite storage characterisation for the reduced realisation. -/
noncomputable section
namespace DiscreteIQC.DirectTerm
open DiscreteIQC.IO OZF DiscreteIQC.IO.Recovery DiscreteIQC.IO.Recovery.Convention MeasureTheory
set_option maxHeartbeats 1600000

theorem pointwise_delay {h : Sig} (hh : Summable fun i => ‖h i‖) :
    Test h ↔ ∃ N : ℕ, 0 < N ∧ delayPrimal h N Set.univ := by
  simp only [delay_primal_iff,Compact.Primal,Set.mem_univ,forall_const]
  constructor
  · rintro ⟨N,hN,M,hm,hc,ε,he,hf⟩
    refine ⟨N,hN,M,hm,hc,ε,he,?_⟩
    have hp : Continuous phase := (fourier (-1) : C(Ω,ℂ)).continuous
    have cw (i : Idx N) : Continuous (fun ω => IO.Recovery.wave h N ω i) := by
      cases i with
      | inl k => exact (hp.pow _).mul continuous_const
      | inr k =>
        simp only [IO.Recovery.wave,freqWindow,Sum.elim_inr,IO.H,smul_apply,
          ContinuousLinearMap.id_apply,smul_eq_mul,mul_one]
        exact (hp.pow _).mul ((IO.Recovery.response_cont hh).sub continuous_const)
    let f := fun ω => density M (IO.Recovery.wave h N ω)
    have cf : Continuous f := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((cw i).inner (𝕜 := ℝ) (cw j))
    have ha : ∀ᵐ t ∂μ, f t ≤ -ε := by
      filter_upwards [hf] with t ht
      simpa [f,IO.Recovery.wave] using ht 1
    exact fun ω => (isClosed_le cf (continuous_const (y := -ε))).closure_subset
      (Measure.dense_of_ae ha ω)
  · rintro ⟨N,hN,hP⟩
    exact WindowTest.test (h:=h) (N:=N) hP hN

theorem delay_iff {h : Sig} {k D : ℝ} (hz : h 0 = 0)
    (hh : Summable fun j => ‖h j‖) (hk : 0 < k) (hd : 0 < 1-k*D) :
    Absolute h D k ↔ ∃ N : ℕ, 0 < N ∧ delayPrimal (newK k D • h) N Set.univ := by
  apply (proper_iff_cop hz hh hk hd).trans
  apply pointwise_delay
  simpa [norm_mul] using hh.mul_left ‖newK k D‖

open Converse
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- G records the strictly proper part, with reciprocal slope b = 1/k - D.
The storage conclusion is existential and may change the window. -/
theorem proper_characterisation (G : Plant E) (hs : Schur G) {k D : ℝ}
    (hk : 0 < k) (hd : 0 < 1-k*D) (hb : G.b = 1/k - D) :
    (Absolute (impulse G) D k ↔
      ∃ N : ℕ, 0 < N ∧ delayPrimal (newK k D • impulse G) N Set.univ) ∧
    (Absolute (impulse G) D k ↔ KYPLink.SignedTest G) ∧
    (Absolute (impulse G) D k ↔ LMI.Test G true) := by
  have hh := impulse_summable G hs
  have hz : impulse G 0 = 0 := rfl
  have htest := proper_iff_cop hz hh hk hd
  have eb : newK k D = G.b⁻¹ := by rw [hb,← reciprocal hk hd,one_div,inv_inv]
  rw [eb] at htest
  exact ⟨delay_iff hz hh hk hd,htest.trans (KYPLink.frequency_iff_signed G hs),
    htest.trans ((theorem2 G hs).2.2 true)⟩

end DiscreteIQC.DirectTerm
