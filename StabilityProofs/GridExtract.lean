import StabilityProofs.GridPlant
noncomputable section
namespace DiscreteIQC.IO.Grid
open OZF Finset Periodic Recovery
open scoped Fin.NatCast ComplexConjugate Real InnerProductSpace
set_option maxHeartbeats 1200000
variable {p N : ℕ} [NeZero p] {h : Sig}

/-- Original completely positive certificate, with each band on the grid.
Repeated frequencies and weights of zero are allowed. -/
def Supported (h : Sig) (p N : ℕ) : Prop :=
  ∃ c : CPDual h N, ∀ j, ∃ m : Fin p, c.freq j = grid m

def Orbit (h : Sig) (hh : Summable fun k => ‖h k‖) (p : ℕ) [NeZero p] : Prop :=
  ∃ y x : Vec p, K y x ∧ 0 < sq y ∧ y+x = circ h hh p y

variable (hh : Summable fun k => ‖h k‖)

theorem residual_zero (d : Dual h p) (bands : ∀ j, ∃ m : Fin p, d.freq j = grid m)
    (j : Fin d.atoms) : d.y j + d.x j = circ h hh p (d.y j) := by
  let C := circ h hh p
  have pair (g : ℝ) :
      ∑ l, (g * sq (d.y l + d.x l - C (d.y l)) - sq (d.y l)) = -(p:ℝ) := by
    have e (l : Fin d.bands) : density (Periodic.P C g)
        (freqWindow (delays p) (d.freq l) (H h (d.freq l) 1) 1) = -(p:ℝ) := by
      obtain ⟨m,hm⟩ := bands l
      rw [hm]
      exact zero_error hh m g
    have q := d.moment (Periodic.P C g)
    simpa only [Periodic.value,e,← sum_mul,d.prob,one_mul] using q
  have e := pair 1
  have z := pair 0
  simp only [sum_sub_distrib,one_mul,zero_mul,sum_const_zero] at e z
  have t : ∑ l, sq (d.y l + d.x l - C (d.y l)) = 0 := by linarith
  have nn (v : Vec p) : 0 ≤ sq v := sum_nonneg (fun i _ => sq_nonneg _)
  have a := (sum_eq_zero_iff_of_nonneg (fun l _ => nn _)).mp t j (mem_univ _)
  apply sub_eq_zero.mp
  funext i
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg _)).mp (show ∑ i, ((d.y j + d.x j - C (d.y j)) i)^2 = 0 from a)
      i (mem_univ _))

theorem extract_orbit (hc : Supported h p p) : Orbit h hh p := by
  obtain ⟨c,b⟩ := hc
  let d := c.toDual
  have nz : ∃ j, 0 < (d.y j 0)^2 := by
    by_contra! z
    have a := sum_nonpos (s:=univ) (fun j _ => z j)
    rw [d.mass] at a
    norm_num at a
  obtain ⟨j,hj⟩ := nz
  refine ⟨d.y j,d.x j,d.graph j,?_,residual_zero hh d b j⟩
  exact hj.trans_le (single_le_sum (f:=fun i => (d.y j i)^2) (fun _ _ => sq_nonneg _) (mem_univ _))

omit [NeZero p] in
/-- Nonnegative increments retain precisely the specified frequencies. -/
theorem pack (d : Dual h N) (b : ∀ j, ∃ m : Fin p, d.freq j = grid m) :
    Supported h p N := by
  let σ := fun j => (common (d.graph j)).choose
  let u := fun j => Sum.elim (gaps (σ j) (d.y j)) (gaps (σ j) (d.x j))
  refine ⟨⟨d.atoms,σ,u,?_,d.bands,d.freq,d.weight,d.pos,d.prob,?_⟩,b⟩
  · intro j i
    obtain ⟨a,c⟩ := (common (d.graph j)).choose_spec
    cases i with
    | inl k => exact sub_nonneg.mpr (a k.castSucc_lt_succ.le)
    | inr k => exact sub_nonneg.mpr (c k.castSucc_lt_succ.le)
  intro M
  rw [← d.moment]
  apply sum_congr rfl
  intro j _
  rw [OZF.congruence]
  change full M (OZF.lift (σ j) (gaps (σ j) (d.y j)))
    (OZF.lift (σ j) (gaps (σ j) (d.x j))) = _
  rw [reconstruct,reconstruct]
end DiscreteIQC.IO.Grid
