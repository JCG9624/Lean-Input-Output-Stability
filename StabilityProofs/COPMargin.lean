import StabilityProofs.Transfer
import InputOutput.DiscreteTime.COPEquivalence

open Finset
open DiscreteIQC.IO (Physical Test sectionMap conv sections physical_iff)
open DiscreteIQC.OZF (Vec)
open DiscreteIQC.IO.Recovery (CPDual ArbitrarilyLarge Witness equivalence)
noncomputable section
namespace Andrey
variable {κ : ℝ}

theorem slope_iff (hk : 0 < κ) (φ : ℝ → ℝ) :
    Slope κ φ ↔ DiscreteIQC.OZF.Slope (fun t => φ t / κ) := by
  constructor
  · rintro ⟨h,f⟩
    refine ⟨by simp [h],?_,?_⟩
    · intro a b hab
      exact div_le_div_of_nonneg_right (f a b hab).1 hk.le
    intro a b hab
    have l := (div_le_iff₀ hk).mpr (show φ b-φ a ≤ (b-a)*κ by
      rw [mul_comm]; exact (f a b hab).2)
    rw [sub_div] at l
    change a - φ a/κ ≤ b - φ b/κ
    linarith
  rintro ⟨h,f,g⟩
  refine ⟨(div_eq_zero_iff.mp h).resolve_right hk.ne',?_⟩
  intro a b hab
  have l : a - φ a/κ ≤ b - φ b/κ := g hab
  refine ⟨(div_le_div_iff_of_pos_right hk).mp (f hab),?_⟩
  rw [mul_comm,← div_le_iff₀ hk,sub_div]
  linarith

def pref (v : Sig) (N : ℕ) : Vec N := fun i => v i.val

theorem energy_pref (v : Sig) (N : ℕ) :
    energy v N = DiscreteIQC.IO.sq (pref v N) := by
  exact (Fin.sum_univ_eq_sum_range (fun i => (v i)^2) N).symm

theorem residual_pref {s y d : Sig} (h : Plant s y d) (N : ℕ) :
    pref d N = pref s N - sectionMap impulse N (pref y N) := by
  have e := transfer_iff.mp h
  funext i
  have he := congrFun e i.val
  rw [Pi.sub_apply,sections impulse N y i] at he
  change d i.val = s i.val - sectionMap impulse N (fun j => y j.val) i
  linarith

theorem physical_bridge (hk : 0 < κ) : Stable κ ↔ Physical impulse κ := by
  constructor
  · rintro ⟨g,hg,bound⟩
    refine ⟨g,hg,?_⟩
    intro N φ hφ v
    let s : Sig := fun i => if l : i < N then v ⟨i,l⟩ else 0
    let d := s - conv impulse (φ ∘ s)
    have pl : Loop φ d s := transfer_iff.mpr (by unfold d; abel)
    have e : pref s N = v := by funext i; simp [pref,s]
    have ev : pref (φ ∘ s) N = φ ∘ v := by
      change φ ∘ pref s N = _
      rw [e]
    have l := bound φ ((slope_iff hk φ).mpr hφ) d N
    rw [← (unique _ _ _).mp pl,energy_pref,energy_pref,residual_pref pl,e,ev] at l
    exact l
  rintro ⟨g,hg,bound⟩
  refine ⟨g,hg,?_⟩
  intro φ hφ d N
  have pl : Loop φ d (solve φ d) := (unique _ _ _).mpr rfl
  rw [energy_pref,energy_pref,residual_pref pl]
  exact bound N φ ((slope_iff hk φ).mp hφ) (pref (solve φ d) N)

theorem physical_margin (hk : 0 < κ) : Physical impulse κ ↔ κ < 73/34 :=
  (physical_bridge hk).symm.trans (exact_margin hk.le)

theorem cop_margin (hk : 0 < κ) : Test (κ • impulse) ↔ κ < 73/34 :=
  (physical_iff impulse hk rfl summable_impulse).symm.trans (physical_margin hk)

theorem dual_margin (hk : 0 < κ) :
    ArbitrarilyLarge (κ • impulse) ↔ 73/34 ≤ κ :=
  (equivalence hk (by rfl : impulse 0 = 0) summable_impulse).1.symm.trans
    ((not_congr (cop_margin hk)).trans not_lt)

theorem all_windows_margin (hk : 0 < κ) :
    (∀ n : ℕ, 0 < n → Nonempty (CPDual (κ • impulse) n)) ↔ 73/34 ≤ κ :=
  (equivalence hk (by rfl : impulse 0 = 0) summable_impulse).2.2.2.2.symm.trans
    ((not_congr (cop_margin hk)).trans not_lt)

theorem decaying_witness_margin (hk : 0 < κ) :
    Witness impulse κ ↔ 73/34 ≤ κ :=
  (equivalence hk (by rfl : impulse 0 = 0) summable_impulse).2.1.symm.trans
    (dual_margin hk)

end Andrey
#print axioms Andrey.physical_margin
#print axioms Andrey.cop_margin
#print axioms Andrey.dual_margin
#print axioms Andrey.all_windows_margin
#print axioms Andrey.decaying_witness_margin
