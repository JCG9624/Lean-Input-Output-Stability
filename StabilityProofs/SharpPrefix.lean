import StabilityProofs.SharpEnergy
noncomputable section
namespace DiscreteIQC.IO.Gap
open OZF Periodic Recovery Finset Filter
open scoped Topology
set_option maxHeartbeats 1400000
variable {h : Sig} (hh : Summable fun j => ‖h j‖) {p : ℕ} [NeZero p] {c r : ℝ}


theorem sharp_prefix (h0 : h 0 = 0) (hc : 0 < c) (hr : c < r)
    (hb : cost h p ≤ p*(r-c)^2)
    (test : Pass (circ h hh p) ((r^2)⁻¹)) (n : ℕ) : Prefix h n ((c^2)⁻¹) := by
  have hr0 := hc.trans hr
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have small : (r^2)⁻¹ * cost h p < (p:ℝ) := by
    rw [inv_mul_lt_iff₀ (sq_pos_of_pos hr0),mul_comm (r^2)]
    exact hb.trans_lt (mul_lt_mul_of_pos_left (by nlinarith) hp)
  have rob := (convolution_iff h h0 hh).mpr
    (finite_test h hh (by positivity) test small)
  intro φ sl s
  let W := wellposed h h0 φ 1
  let d := DiscreteIQC.residual (conv h ∘ memory φ) 1 (pad s)
  let u := W.solve (cut n d)
  have eq : u - conv h (memory φ u) = cut n d := by
    have e := W.right (cut n d)
    change u - (1:ℝ) • conv h (memory φ u) = _ at e
    rwa [one_smul] at e
  have fu := bounded_response hh rob sl u _ eq ⟨_,cut_bound (energy ℝ) d n⟩
  let v : S := ⟨u,(finite_iff_mem _).mp fu⟩
  let w := (gain sl).restrict₂ v
  have dv : v - (conv_gain h hh).restrict₂ w = prefix₂ n d := by
    apply lp.ext
    exact eq
  have hs : (fun i : Fin n => w i.val) = φ ∘ s := by
    have z : cut n u = cut n (pad s) := by
      unfold u
      rw [W.causal]
      unfold d
      rw [W.left]
    funext i
    have t := congrFun z i.val
    simp only [cut,ite_eq_left i.isLt,padAt] at t
    change φ (u i.val) = φ (s i)
    rw [t]
  have hd : (fun i : Fin n => d i.val) = s - sectionMap h n (φ ∘ s) := by
    have eq' : (fun i : Fin n => memory φ (pad s) i.val) = φ ∘ s := by
      ext i; simp [memory,padAt]
    funext i
    simp only [d,DiscreteIQC.residual,one_smul,Function.comp_apply,Pi.sub_apply,padAt,
       sections h n,eq']
  have e : c^2*‖w‖^2 ≤ ‖v-(conv_gain h hh).restrict₂ w‖^2 :=
    global_estimate hh hc hr hb test sl v
  rw [dv,prefix_sq,en_vec,hd] at e
  have hw := (bounded_iff_norm w _).mpr (le_refl _) n
  rw [en_vec,hs] at hw
  rw [le_inv_mul_iff₀ (sq_pos_of_pos hc)]
  exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans e

end DiscreteIQC.IO.Gap
