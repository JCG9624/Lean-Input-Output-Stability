import InputOutput.DiscreteTime.COPMoments
import StabilityProofs.Gains
import StabilityProofs.Minimum
noncomputable section
namespace DiscreteIQC.IO.Gap
open OZF Periodic Recovery Finset Filter
open scoped Topology
set_option maxHeartbeats 1400000
variable {h : Sig} (hh : Summable fun j => ‖h j‖) {p : ℕ} [NeZero p] {c r : ℝ}

lemma rn (A : Vec p →ₗ[ℝ] Vec p) : 0 ≤ rho A := by
  obtain ⟨_,_,_,_,e⟩ := (attained A).1
  exact e ▸ Real.sqrt_nonneg _
lemma test_rho (A : Vec p →ₗ[ℝ] Vec p) (hr : 0 < rho A) :
    Pass A ((rho A ^ 2)⁻¹) := by
  rw [graph_pass]
  intro y x g
  rw [le_inv_mul_iff₀ (sq_pos_of_pos hr)]
  rcases (sq0 y).eq_or_lt with e|e
  · rw [← e,mul_zero]; exact sq0 _
  let a := (Real.sqrt (sq y))⁻¹
  have u : sq (a • y) = 1 := by
    rw [scale_sq,show a^2 = (sq y)⁻¹ by simp [a,inv_pow,Real.sq_sqrt e.le],inv_mul_cancel₀ e.ne']
  have b : K (a • y) (a • x) := graph_scale (z:=Sum.elim y x) g a
  have l := (attained A).2 (show Real.sqrt (sq (a • y + a • x - A (a • y))) ∈ values A from
    ⟨_,_,b,u,rfl⟩)
  rw [map_smul,← smul_add,← smul_sub,scale_sq] at l
  have t := pow_le_pow_left₀ (rn A) l 2
  rw [Real.sq_sqrt (mul_nonneg (sq_nonneg _) (sq0 _)),show a^2 = (sq y)⁻¹ by
    simp [a,inv_pow,Real.sq_sqrt e.le],le_inv_mul_iff₀ e,mul_comm] at t
  exact t

def boundary (h : Sig) (n : ℕ) := Real.sqrt (cost h n / n)

theorem upper : beta h ≤ rho (circ h hh p) := by
  by_cases ne : (gains h).Nonempty
  · have m := (least ne).1
    have a := pos m
    have t : Pass (circ h hh p) (sInf (gains h)^2) :=
      periodic_of_prefix h hh (sq_pos_of_pos a) m.2
    obtain ⟨y,x,g,e,q⟩ := (attained (circ h hh p)).1
    have z := (graph_pass _ _).mp t y x g
    rw [e,← Real.sq_sqrt (sq0 (y+x-circ h hh p y)),q,← mul_pow] at z
    rw [beta,inv_le_iff_one_le_mul₀ a]
    nlinarith [mul_nonneg a.le (rn (circ h hh p))]
  · rw [beta,Set.not_nonempty_iff_eq_empty.mp ne,Real.sInf_empty,inv_zero]
    exact rn _

theorem lower (h0 : h 0 = 0) : rho (circ h hh p) - boundary h p ≤ beta h := by
  by_contra! bad
  obtain ⟨d,bd,dr⟩ := exists_between bad
  have hd := (bn h).trans_lt bd
  have b := Real.sqrt_nonneg (cost h p / p)
  unfold boundary at dr
  have hr : d < rho (circ h hh p) := by linarith
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hb : cost h p ≤ p*(rho (circ h hh p)-d)^2 := by
    rw [mul_comm,← div_le_iff₀ hp]
    exact (Real.sqrt_le_iff.mp (show Real.sqrt (cost h p / p) ≤ rho (circ h hh p)-d by linarith)).2
  have m : d⁻¹ ∈ gains h := by
    refine ⟨by positivity,?_⟩
    rw [inv_pow]
    exact sharp_prefix hh h0 hd hr hb (test_rho _ (hd.trans hr))
  have l := inv_le_inv₀ (by positivity : 0 < d⁻¹) (pos (least ⟨_,m⟩).1) |>.mpr
    (csInf_le (bounded h) m)
  rw [inv_inv] at l
  exact bd.not_ge l
end DiscreteIQC.IO.Gap
