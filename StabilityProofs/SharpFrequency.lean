import InputOutput.DiscreteTime.Periodic
import InputOutput.DiscreteTime.RecoveryExtract
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace DiscreteIQC.IO.Gap
open OZF Periodic Recovery Finset Filter
open scoped Topology
set_option maxHeartbeats 1400000
variable {h : Sig} (hh : Summable fun j => ‖h j‖) {p : ℕ} [NeZero p] {c r : ℝ}

/-- Young's inequality with the split r = c + (r-c). -/
theorem young (hc : 0 < c) (hr : c < r) (u v : ℂ) :
    c*(r-c)*‖u+v‖^2 ≤ (r-c)*r*‖u‖^2+c*r*‖v‖^2 := by
  have a := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2)
    (mul_nonneg hc.le (sub_nonneg.mpr hr.le))
  exact a.trans (by nlinarith only [sq_nonneg ((r-c)*‖u‖-c*‖v‖)])

theorem off_graph (hc : 0 < c) (hr : c < r)
    (hb : cost h p ≤ p*(r-c)^2) (ω : Ω) (a b : ℂ) :
    c*r*density (Periodic.P (circ h hh p) ((r^2)⁻¹))
      (freqWindow (delays p) ω a b) ≤
        (p:ℝ)*(‖a - H h ω b‖^2 - c^2*‖b‖^2) := by
  let L := circ h hh p
  let y := fun i : Fin p => phase ω ^ delays p i * b
  let x := fun i : Fin p => phase ω ^ delays p i * (a-b)
  let w := fun i : Fin p => phase ω ^ delays p i * (response h ω * b-b)
  change c*r*density _ (Sum.elim y x) ≤ _
  rw [Periodic.complex_value]
  have hy (i : Fin p) : ‖y i‖ = ‖b‖ := by simp [y,norm_pow,phase_norm]
  have err (i : Fin p) : ‖Periodic.error L y w i‖^2 ≤ 4 * (tailMass h i.val ^ 2 * ‖b‖^2) := by
    have h1 : ‖IO.error h y w i‖ ≤ tailMass h i.val * ‖b‖ := by
      unfold y w
      rw [error_eval,norm_mul,norm_pow,phase_norm,one_pow,one_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (tail_bound h hh ω i.val) (norm_nonneg _)
    have h2 := cclose h hh y ‖b‖ hy i
    have h3 : ‖Periodic.error L y w i‖ ≤ 2 * (tailMass h i.val * ‖b‖) := by
      rw [two_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ k : Fin (i.val+1),
        (h k.val : ℂ) * y (back i k)) _).trans
          (add_le_add h1 (by rw [norm_sub_rev]; exact h2))
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (by ring)
  have step (i : Fin p) :
      c*(r-c)*‖Periodic.error L y x i‖^2 ≤ (r-c)*r*‖a-H h ω b‖^2 +
        c*r*(4*(tailMass h i.val ^ 2 * ‖b‖^2)) := by
    have e : Periodic.error L y x i =
        phase ω ^ delays p i * (a-H h ω b) + Periodic.error L y w i := by
      change _ = phase ω ^ delays p i * (a-response h ω * b) + _
      unfold Periodic.error x w
      ring
    rw [e]
    apply (young hc hr _ _).trans
    rw [norm_mul,norm_pow,phase_norm,one_pow,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (err i) (mul_nonneg hc.le (hc.trans hr).le))
  have t := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum,← mul_sum,← sum_mul,← mul_assoc (4:ℝ)] at t
  have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖b‖))
    (mul_nonneg hc.le (hc.trans hr).le)
  have hyt : (∑ i, ‖y i‖^2) = (p:ℝ)*‖b‖^2 := by simp [hy]
  rw [hyt]
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr hr) (hc.trans hr))
  have hr0 := hc.trans hr
  unfold cost at ha
  field_simp
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hr)
  unfold L at t
  linarith only [t,ha]
end DiscreteIQC.IO.Gap
