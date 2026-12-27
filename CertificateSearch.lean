import FiniteCertificate
namespace FiniteCOP
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery Peak

/-- Return the first certificate in 0,...,n. None is inconclusive. -/
def search (D : Data) : ℕ → Option ℕ
  | 0 => if certify D 0 then some 0 else none
  | n+1 => match search D n with
    | some j => some j
    | none => if certify D (n+1) then some (n+1) else none

variable {D : Data} {h : Sig}

theorem search_spec (D : Data) (n : ℕ) :
    match search D n with
    | some j => j ≤ n ∧ certify D j = true ∧ ∀ i < j, certify D i ≠ true
    | none => ∀ i ≤ n, certify D i ≠ true := by
  induction n with
  | zero =>
    rw [search]
    by_cases e : certify D 0 = true <;> simp [e]
  | succ n ih =>
    rw [search]
    cases e : search D n with
    | some j =>
      rw [e] at ih
      exact ⟨Nat.le.step ih.1,ih.2⟩
    | none =>
      rw [e] at ih
      simp only
      by_cases bad : certify D (n+1) = true
      · rw [ite_eq_left bad]
        exact ⟨le_rfl,bad,fun i hi => ih i (by omega)⟩
      rw [ite_eq_right bad]
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|l
      · exact bad
      exact ih i (by omega)

theorem search_accepts (D : Data) (n : ℕ) :
    (∃ j, search D n = some j) ↔ certify D n = true := by
  have h := search_spec D n
  cases e : search D n with
  | some j =>
    rw [e] at h
    exact ⟨fun _ => persists h.1 h.2.1,fun _ => ⟨j,rfl⟩⟩
  | none =>
    rw [e] at h
    simp [h n le_rfl]

theorem semidecision (M : Model D h) :
    EnergyStable h D.k ↔ ∃ n j, search D n = some j := by
  simp only [search_accepts,finite_energy M]

theorem sound (M : Model D h) {n j : ℕ} (e : search D n = some j) :
    EnergyStable h D.k := (semidecision M).mpr ⟨n,j,e⟩

theorem complete (M : Model D h) (s : EnergyStable h D.k) :
    ∃ n, ∀ m ≥ n, ∃ j, search D m = some j := by
  obtain ⟨n,h⟩ := (eventually_accept M).mp s
  exact ⟨n,fun m l => (search_accepts D m).mpr (h m l)⟩

theorem never_accepts (M : Model D h) (s : ¬ EnergyStable h D.k) (n : ℕ) :
    search D n = none := by
  cases e : search D n with
  | none => rfl
  | some j => exact (s (sound M e)).elim
end FiniteCOP
