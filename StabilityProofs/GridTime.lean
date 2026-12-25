import StabilityProofs.Theorem6
import Mathlib.Data.ZMod.Defs
open scoped Fin.CommRing
noncomputable section
namespace DiscreteIQC.IO.Grid
open OZF Finset Periodic Recovery
open scoped Fin.NatCast ComplexConjugate Real InnerProductSpace
set_option maxHeartbeats 1200000
variable {p N : ℕ} [NeZero p] {h : Sig}

/-- Steady state on the whole integer axis. The plant maps y to s.
The least period may divide p. -/
def PeriodicSolution (h : Sig) (p : ℕ) (k : ℝ) :=
  ∃ (φ : ℝ → ℝ) (y : ℤ → ℝ), Admissible k φ ∧ Function.Periodic y (p:ℤ) ∧
    (∃ t, y t ≠ 0) ∧ ∀ t : ℤ, φ (∑' j : ℕ, h j * y (t-j)) = y t

theorem representative {y : ℤ → ℝ} (a : Function.Periodic y (p:ℤ)) (t : ℤ) :
    y ((t : Fin p).val : ℤ) = y t := by
  rw [Fin.val_intCast,Int.toNat_of_nonneg (Int.emod_nonneg t (by exact_mod_cast NeZero.ne p))]
  have e := a.int_mul (t/(p:ℤ)) (t%(p:ℤ))
  rw [Int.cast_id,mul_comm,Int.emod_add_mul_ediv] at e
  exact e.symm

variable (hh : Summable fun j => ‖h j‖) {k : ℝ}

theorem time_iff : Solution h hh p k ↔ PeriodicSolution h p k := by
  constructor
  · rintro ⟨φ,y,g,z,e⟩
    refine ⟨φ,fun t => y (t:Fin p),g,?_,?_,?_⟩
    · intro t
      simp
    · obtain ⟨i,l⟩ := Function.ne_iff.mp ((positive_sq y).mp z)
      exact ⟨(i.val:ℤ), by simpa using l⟩
    · intro t
      simpa [circ] using e (t:Fin p)
  · rintro ⟨φ,y,g,a,⟨t,z⟩,e⟩
    let v : Vec p := fun i => y i.val
    have r (t : ℤ) : v (t:Fin p) = y t := representative a t
    refine ⟨φ,v,g,(positive_sq v).mpr ?_,?_⟩
    · intro eq
      exact z ((r t).symm.trans (congrFun eq _))
    intro i
    have q (j : ℕ) : y ((i.val:ℤ)-j) = v (i-(j:Fin p)) := by
      simpa using (r ((i.val:ℤ)-j)).symm
    have l := e i.val
    simp_rw [q] at l
    exact l

include hh in
theorem grid_iff_periodic (hk : 0 < k) :
    Supported (k • h) p p ↔ PeriodicSolution h p k :=
  (theorem6 hh hk).trans (time_iff hh)
end DiscreteIQC.IO.Grid
