module
public import InputOutput.DiscreteTime.Recovery
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology
variable {h : Sig}

/-- Raw completely positive decomposition. Each nonnegative column has
its own anchored ordering. The moment equality is tested against M. -/
structure CPDual (h : Sig) (N : ℕ) where
  atoms : ℕ
  perm : Fin atoms → OZF.Order N
  u : Fin atoms → Idx N → ℝ
  nonneg : ∀ j, 0 ≤ u j
  bands : ℕ
  freq : Fin bands → Ω
  weight : Fin bands → ℝ
  pos : ∀ j, 0 ≤ weight j
  prob : ∑ j, weight j = 1
  moment : ∀ M : Block N,
    (∑ j, quad ((transfer (perm j)).transpose * M * transfer (perm j)) (u j)) =
      ∑ k, weight k * density M (freqWindow (delays N) (freq k) (H h (freq k) 1) 1)

def CPDual.toDual {N : ℕ} (c : CPDual h N) : Dual h N where
  atoms := c.atoms
  y j := OZF.lift (c.perm j) (c.u j ∘ Sum.inl)
  x j := OZF.lift (c.perm j) (c.u j ∘ Sum.inr)
  graph j i k := by
    let q := fun a b : Vec N => (anchor a i-anchor a k)*(anchor b i-anchor b k)
    have hv : Valid q := fun _ _ hk => hk i k
    exact (valid_iff_cop q).mp hv (c.perm j) _ _
      (fun l => c.nonneg j (.inl l)) (fun l => c.nonneg j (.inr l))
  bands := c.bands
  freq := c.freq
  weight := c.weight
  pos := c.pos
  prob := c.prob
  moment M := by simpa only [OZF.congruence] using c.moment M

/-- Direct entry point from nonnegative columns. -/
theorem recoverCP {κ : ℝ} (hk : 0 < κ) (h0 : h 0 = 0)
    (hh : Summable fun i => ‖h i‖)
    (hd : ∀ m : ℕ, ∃ N ≥ m, Nonempty (CPDual (κ • h) N)) :
    ∃ (φ : ℝ → ℝ) (d : Sig), φ 0 = 0 ∧ Continuous φ ∧ (∀ t, |φ t| ≤ κ) ∧
      (∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ κ*(b-a)) ∧
      FiniteEnergy (energy ℝ) d ∧
      ¬ FiniteEnergy (energy ℝ) (φ ∘ solve h φ 1 d) ∧
      Tendsto (φ ∘ solve h φ 1 d) atTop (𝓝 0) := by
  apply recover hk h0 hh
  intro m
  obtain ⟨N,l,⟨c⟩⟩ := hd m
  exact ⟨N,l,⟨c.toDual⟩⟩


theorem dual_iff_cp {N : ℕ} : Nonempty (Dual h N) ↔ Nonempty (CPDual h N) := by
  refine ⟨?_,fun ⟨c⟩ => ⟨c.toDual⟩⟩
  rintro ⟨d⟩
  let σ := fun j => (common (d.graph j)).choose
  let u := fun j => Sum.elim (gaps (σ j) (d.y j)) (gaps (σ j) (d.x j))
  refine ⟨⟨d.atoms,σ,u,?_,d.bands,d.freq,d.weight,d.pos,d.prob,?_⟩⟩
  · intro j i
    obtain ⟨p,q⟩ := (common (d.graph j)).choose_spec
    cases i with
    | inl k => exact sub_nonneg.mpr (p k.castSucc_lt_succ.le)
    | inr k => exact sub_nonneg.mpr (q k.castSucc_lt_succ.le)
  intro M
  rw [← d.moment]
  apply sum_congr rfl
  intro j _
  rw [OZF.congruence]
  change full M (OZF.lift (σ j) (gaps (σ j) (d.y j)))
    (OZF.lift (σ j) (gaps (σ j) (d.x j))) = _
  rw [reconstruct,reconstruct]

end DiscreteIQC.IO.Recovery
