import StabilityProofs.PhysicalGain
import StabilityProofs.PhysicalResidual
noncomputable section
namespace DiscreteIQC.IO.Gap
open OZF Periodic Recovery Finset Filter
open scoped Topology
set_option maxHeartbeats 1400000
variable {h : Sig} (hh : Summable fun j => ‖h j‖) {p : ℕ} [NeZero p] {c r : ℝ}

variable {k : ℝ} (hk : 0 < k) (h0 : h 0 = 0)

include hk h0 in
theorem proposition8_bounds (p : ℕ) [NeZero p] :
    max 0 (periodicResidual hh p k - boundary h p) ≤ reciprocal h k ∧
    reciprocal h k ≤ periodicResidual hh p k := by
  rw [reciprocal_eq hk,periodicResidual,(res_min hh hk).csInf_eq]
  refine ⟨max_le (div_nonneg (bn _) hk.le) ?_,div_le_div_of_nonneg_right
    (upper (scaled h hh k)) hk.le⟩
  have l := lower (p:=p) (scaled h hh k) (by simp [h0])
  rw [boundary_scale _ _ hk] at l
  have t := div_le_div_of_nonneg_right l hk.le
  rwa [sub_div,mul_div_cancel_left₀ _ hk.ne'] at t

include hk h0 in
theorem proposition8_limit :
    Tendsto (fun n : ℕ => periodicResidual hh (n+1) k) atTop (𝓝 (reciprocal h k)) := by
  have t := (vanish h).comp (tendsto_add_atTop_nat 1)
  have u := t.const_add (reciprocal h k)
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
  · exact fun n => (proposition8_bounds hh hk h0 (n+1)).2
  · intro n
    exact sub_le_iff_le_add.mp ((le_max_right _ _).trans (proposition8_bounds hh hk h0 (n+1)).1)

include hk h0 in
theorem proposition8_stability :
    Physical h k ↔ ∃ p : ℕ, ∃ _ : NeZero p, periodicResidual hh p k > boundary h p := by
  have b : Physical h k ↔ 0 < reciprocal h k := by
    rw [normalize h hk,stable_beta,reciprocal_eq hk,div_pos_iff_of_pos_right hk]
  rw [b]
  constructor
  · intro a
    obtain ⟨n,bn',pn⟩ := ((vanish h).eventually (gt_mem_nhds a) |>.and (eventually_gt_atTop 0)).exists
    let inst : NeZero n := ⟨pn.ne'⟩
    exact ⟨n,inferInstance,bn'.trans_le (proposition8_bounds hh hk h0 n).2⟩
  · rintro ⟨n,i,e⟩
    exact (sub_pos.mpr e).trans_le ((le_max_right _ _).trans (proposition8_bounds hh hk h0 n).1)

include hk h0 in
theorem infinite_limit (unstable : ¬ Physical h k) :
    gammaStar h k = ⊤ ∧ Tendsto (fun n : ℕ => periodicResidual hh (n+1) k) atTop (𝓝 0) := by
  have e : gammaStar h k = ⊤ := by simp [gammaStar,mt (exists_common hk).mpr unstable]
  exact ⟨e,by simpa [reciprocal,e] using proposition8_limit hh hk h0⟩
end DiscreteIQC.IO.Gap
