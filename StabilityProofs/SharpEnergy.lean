import StabilityProofs.SharpFrequency
noncomputable section
namespace DiscreteIQC.IO.Gap
open OZF Periodic Recovery Finset Filter
open scoped Topology
set_option maxHeartbeats 1400000
variable {h : Sig} (hh : Summable fun j => ‖h j‖) {p : ℕ} [NeZero p] {c r : ℝ}

open MeasureTheory

theorem global_estimate (hc : 0 < c) (hr : c < r)
    (hb : cost h p ≤ p*(r-c)^2)
    (test : Pass (circ h hh p) ((r^2)⁻¹))
    {φ : ℝ → ℝ} (sl : Slope φ) (v : S) :
    let w := (gain sl).restrict₂ v
    c^2*‖w‖^2 ≤ ‖v-(conv_gain h hh).restrict₂ w‖^2 := by
  let w := (gain sl).restrict₂ v
  let u := (conv_gain h hh).restrict₂ w
  let d := v-u
  let M := Periodic.P (circ h hh p) ((r^2)⁻¹)
  let D := delays p
  have good : 0 ≤ Q (blockForm D M) v w := by
    simpa only [one_smul] using soft D ((pass_iff _ _).mp test) sl zero_le_one le_rfl v
  have ia (z : S) : Integrable (fun ω => ‖FT z ω‖^2) μ :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp (FT z)) (by decide)
  have sub : ∀ᵐ ω ∂μ, FT d ω = FT v ω - FT u ω := by
    unfold d
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have est : c*r*Q (blockForm D M) v w ≤ (p:ℝ)*(‖d‖^2 - c^2*‖w‖^2) := by
    rw [parseval_block,← DiscreteIQC.parseval Complex.ofRealLI d,
      ← DiscreteIQC.parseval Complex.ofRealLI w,← integral_const_mul,← integral_const_mul,
      ← integral_sub (ia d) ((ia w).const_mul _),← integral_const_mul]
    apply integral_mono_ae ((OZF.integrable _ _ _).const_mul _) (((ia d).sub ((ia w).const_mul _)).const_mul _)
    filter_upwards [spectrum_ae D v w,conv_rep h hh w,sub] with ω e a b
    change FT u ω = H h ω (FT w ω) at a
    change c*r*density M (spectrum D (v,w) ω) ≤ (p:ℝ)*(‖FT d ω‖^2 - c^2*‖FT w ω‖^2)
    rw [e,b,a]
    exact off_graph hh hc hr hb ω _ _
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg (mul_nonneg hc.le (hc.trans hr).le) good).trans est) hp)

include hh in
theorem bounded_response (rob : Robust h) {φ : ℝ → ℝ} (sl : Slope φ)
    (s d : Sig) (eq : s-conv h (memory φ s) = d) (fd : FiniteEnergy (energy ℝ) d) :
    FiniteEnergy (energy ℝ) s := by
  obtain ⟨g,hg,test⟩ := rob
  obtain ⟨b,bd⟩ := fd
  have fy : Bound (memory φ s) (g*b) := by
    intro n
    have e : (fun i : Fin n => d i.val) =
        (fun i : Fin n => s i.val) - sectionMap h n (φ ∘ fun i : Fin n => s i.val) := by
      funext i
      rw [← eq,Pi.sub_apply,sections h n]
      rfl
    have t := bd n
    rw [en_vec,e] at t
    rw [en_vec]
    exact (test n φ sl _).trans (mul_le_mul_of_nonneg_left t hg.le)
  have z := (conv_gain h hh).maps_finite (x:=memory φ s) ⟨_,fy⟩
  obtain ⟨a,ha⟩ := z
  rw [sub_eq_iff_eq_add.mp eq]
  exact ⟨2*b+2*a,fun n => (en_add _ _ _).trans (by linarith [bd n,ha n])⟩

end DiscreteIQC.IO.Gap
