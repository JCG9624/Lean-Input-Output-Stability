import DelayReversal

/-! Project the dual and bound its number of atoms in delay coordinates. -/
noncomputable section
namespace DiscreteIQC.IO.Recovery.Convention
variable {h : Sig} {M N : ℕ} {S : Set Ω}

def DelayCP.shorten (c : DelayCP h N) (le : M ≤ N) : DelayCP h M :=
  toDelay (backward ((forward (fromDelay c)).shorten le))

theorem DelayCP.retain (c : DelayCP h N) (le : M ≤ N) :
    (c.shorten le).atoms = c.atoms ∧ (c.shorten le).bands = c.bands ∧
    (c.shorten le).freq = c.freq ∧ (c.shorten le).weight = c.weight :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem delay_projection (le : M ≤ N) :
    delayFeasible h N S → delayFeasible h M S :=
  fun ⟨c,hc⟩ => ⟨c.shorten le,hc⟩

theorem delay_atom_bound (hh : Summable fun i => ‖h i‖) (hc : IsCompact S)
    (hs : S.Nonempty) (hn : 0 < N) (hp : ¬ delayPrimal h N S) :
    ∃ c : DelayCP h N, (∀ j, c.freq j ∈ S) ∧
      c.atoms + c.bands ≤ N * (2*N + 1) + 1 ∧ 0 < c.atoms ∧ 0 < c.bands ∧
      (∀ j, 0 < c.weight j) ∧ (∀ i, c.u i ≠ 0) := by
  rw [delay_primal_iff] at hp
  obtain ⟨c,hw,hb,ha,hf,hp',hu,_⟩ := (Compact.theorem3 hh hc hs hn).2 hp
  exact ⟨toDelay (backward c),hw,hb,ha,hf,hp',hu⟩

end DiscreteIQC.IO.Recovery.Convention
