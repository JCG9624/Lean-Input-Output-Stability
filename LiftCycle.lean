import LiftGradient
/-! Proposition B.1. Exact finite anchored cycles for signed lags. -/
noncomputable section
namespace LiftCOP.FIR
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.OZF Finset
open scoped ComplexConjugate
variable {n : ℕ}

def tone (j : ℤ) (ω : Ω) := phase ω ^ (-j)
def lag (j : ℤ) (ω : Ω) := 1 - tone j ω

theorem entry (i j : Fin n) (ω : Ω) :
    conj (phase ω ^ delays n i) * phase ω ^ delays n j =
    tone ((j.val : ℤ) - i.val) ω := by
  have nz : phase ω ≠ 0 := norm_pos_iff.mp (by rw [phase_norm]; norm_num)
  unfold tone
  rw [show -((j.val : ℤ) - i.val) = (delays n j : ℤ) - (delays n i : ℤ) by
    unfold delays; omega, zpow_sub₀ nz,zpow_natCast,zpow_natCast,div_eq_mul_inv,
    Complex.inv_eq_conj (by rw [norm_pow,phase_norm,one_pow]),mul_comm]

theorem symbol_eq (M : Mat n) (ω : Ω) :
    symbol (delays n) M ω = ∑ i, ∑ j, (M i j : ℂ) * tone ((j.val : ℤ)-i.val) ω := by
  simp only [symbol,mul_assoc,entry]

def edgeTerm (j : Fin n) (ω : Ω) : Fin (n+1) → ℂ :=
  Fin.cases 1 (fun i => lag ((j.val : ℤ)-i.val) ω)

theorem edge_self (j : Fin n) (ω : Ω) : edgeTerm j ω j.succ = 0 := by
  simp [edgeTerm,lag,tone]

theorem atom_sum (σ : Perm n) (ω : Ω) :
    symbol (delays n) (atom σ) ω = ∑ j : Fin n, edgeTerm j ω (σ j.succ) := by
  rw [symbol_eq,sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [atom, Matrix.of_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  cases e : σ j.succ using Fin.cases with
  | zero => simp [edgeTerm,Fin.succ_ne_zero,Ne.symm,apply_ite Complex.ofReal,ite_mul,lag,tone]
  | succ i => simp [edgeTerm,apply_ite Complex.ofReal,ite_mul,lag,tone]

theorem start (i : Fin n) (ω : Ω) :
    symbol (delays n) (atom (Equiv.swap 0 i.succ)) ω = 1 := by
  rw [atom_sum,sum_eq_single i]
  · simp [edgeTerm]
  · intro j _ hj
    rw [Equiv.swap_apply_of_ne_of_ne j.succ_ne_zero (by simpa using hj),edge_self]
  · simp

theorem insert_edge (σ : Perm n) (i j : Fin n) (h : σ 0 = i.succ)
    (fresh : σ j.succ = j.succ) (ω : Ω) :
    symbol (delays n) (atom (σ * Equiv.swap 0 j.succ)) ω =
    symbol (delays n) (atom σ) ω + lag ((j.val : ℤ)-i.val) ω := by
  rw [atom_sum,atom_sum,← sub_eq_iff_eq_add',← sum_sub_distrib,sum_eq_single j]
  · simp [h,fresh,edgeTerm,lag,tone]
  · intro k _ hk
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne k.succ_ne_zero
      (by simpa using hk),sub_self]
  · simp

theorem chain (p : ℕ → Fin n) (j : ℤ) (L : ℕ)
    (hinj : ∀ i ≤ L, ∀ r ≤ L, p i = p r → i = r)
    (step : ∀ i < L, ((p (i+1)).val : ℤ) - (p i).val = j) :
    ∃ σ : Perm n, σ 0 = (p L).succ ∧
      (∀ b : Fin n, (∀ i ≤ L, b ≠ p i) → σ b.succ = b.succ) ∧
      ∀ ω, symbol (delays n) (atom σ) ω = 1 + (L : ℂ) * lag j ω := by
  induction L with
  | zero =>
    refine ⟨Equiv.swap 0 (p 0).succ,by simp,fun b hb => ?_,fun ω => ?_⟩
    · exact Equiv.swap_apply_of_ne_of_ne b.succ_ne_zero (by simpa using hb 0 le_rfl)
    · simp [start]
  | succ L ih =>
    obtain ⟨σ,h,fixb,sym⟩ := ih (fun i hi r hr => hinj i (by omega) r (by omega))
      (fun i hi => step i (by omega))
    let b := p (L+1)
    have fresh : σ b.succ = b.succ := fixb b (fun i hi eq => by
      have a := hinj (L+1) le_rfl i (by omega) eq
      omega)
    refine ⟨σ * Equiv.swap 0 b.succ,by rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left]; exact fresh,?_,?_⟩
    · intro k hk
      rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne k.succ_ne_zero
        (by simpa [b] using hk (L+1) le_rfl)]
      exact fixb k (fun i hi => hk i (by omega))
    · intro ω
      rw [insert_edge σ _ _ h fresh,sym,show (b.val : ℤ) - (p L).val = j from step L (by omega)]
      push_cast
      ring

/-- A chain uses L+1 samples in a window of length at least 1+L|j|. -/
theorem cycle_symbol (j : ℤ) (hj : j ≠ 0) (L : ℕ) (hn : L*j.natAbs < n) :
    ∃ σ : Perm n, ∀ ω, symbol (delays n) (atom σ) ω = 1 + (L : ℂ) * lag j ω := by
  let r (i : ℕ) := if j < 0 then L-i else min i L
  let p (i : ℕ) : Fin n := ⟨r i*j.natAbs,lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (show r i ≤ L by unfold r; split <;> omega)) hn⟩
  have form (i : ℕ) (hi : i ≤ L) :
      ((p i).val : ℤ) = (if j < 0 then (L : ℤ)*j.natAbs else 0) + i*j := by
    change ((r i*j.natAbs : ℕ) : ℤ) = _
    rw [Nat.cast_mul]
    unfold r
    split
    · rw [Nat.cast_sub hi,Int.natCast_natAbs,abs_of_neg (by assumption)]
      ring
    · rw [min_eq_left hi,Int.natCast_natAbs,abs_of_nonneg (by omega)]
      ring
  have inj (i : ℕ) (hi : i ≤ L) (s : ℕ) (hs : s ≤ L) (e : p i = p s) : i = s := by
    have eq := form i hi
    rw [e,form s hs] at eq
    exact_mod_cast mul_right_cancel₀ hj (add_left_cancel eq.symm)
  obtain ⟨σ,_,_,a⟩ := chain p j L inj (fun i hi => by
    rw [form _ hi,form _ hi.le]; push_cast; ring)
  exact ⟨σ,a⟩
end LiftCOP.FIR
