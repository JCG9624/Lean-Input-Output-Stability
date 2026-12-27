import CompactAlternative
import InputOutput.DiscreteTime.COPEquivalence

/-! The compact-set alternative, the grouped CP blocks and the common
bound on the number of graph factors and spectral samples. -/
noncomputable section
namespace DiscreteIQC.IO.Recovery.Compact
open OZF Finset Matrix
open scoped InnerProductSpace
variable {N : ℕ} {h : Sig} {S : Set Ω}

theorem compact_iff (hh : Summable fun i => ‖h i‖) (hc : IsCompact S) (hs : S.Nonempty) :
    ¬ Primal h N S ↔ Feasible h N S := by
  constructor
  · intro hp
    obtain ⟨c,hw,_⟩ := compress hs (Classical.byContradiction fun hz => hp (separate_on hc hh hz))
    exact ⟨c,hw⟩
  exact fun hd hp => incompatible hp hd

/-- Even if the given certificate is arbitrarily large, one with a
bounded TOTAL number of rank-one factors and spectral terms exists. -/
theorem atom_bound (hh : Summable fun i => ‖h i‖) (hc : IsCompact S) (hs : S.Nonempty)
    (hd : Feasible h N S) : Small h N S :=
  compress hs (Classical.byContradiction fun hz => incompatible (separate_on hc hh hz) hd)

/-- Explicit sum of outer products of nonnegative columns. -/
def CP (Q : Block N) : Prop :=
  ∃ (m : ℕ) (v : Fin m → Column N), (∀ j, 0 ≤ v j) ∧
    Q = ∑ j, vecMulVec (v j) (v j)

def block (c : CPDual h N) (σ : OZF.Order N) : Block N :=
  ∑ j : {i // c.perm i = σ}, vecMulVec (c.u j.val) (c.u j.val)

theorem block_cp (c : CPDual h N) (σ : OZF.Order N) : CP (block c σ) := by
  let e := (Fintype.equivFin {i // c.perm i = σ}).symm
  exact ⟨_,fun j => c.u (e j).val,fun j => c.nonneg _,(e.sum_comp
    (fun j => vecMulVec (c.u j.val) (c.u j.val))).symm⟩

def column (c : CPDual h N) (i : Fin c.atoms) : Column N :=
  transfer (c.perm i) *ᵥ c.u i

theorem column_eq (c : CPDual h N) (i : Fin c.atoms) :
    column c i = Sum.elim (c.toDual.y i) (c.toDual.x i) := by
  rw [column,transfer,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
  funext j;cases j <;> rfl

theorem column_graph (c : CPDual h N) (i : Fin c.atoms) : graphOK (column c i) := by
  rw [column_eq]
  exact c.toDual.graph i

theorem grouped (c : CPDual h N) :
    ∑ σ, transfer σ * block c σ * (transfer σ)ᵀ =
      ∑ i, vecMulVec (column c i) (column c i) := by
  rw [← Fintype.sum_fiberwise c.perm (fun i => vecMulVec (column c i) (column c i))]
  apply sum_congr rfl
  intro σ _
  rw [block,Matrix.mul_sum,Matrix.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_vecMulVec,vecMulVec_mul,vecMul_transpose,column,i.property]

def spectral (h : Sig) (N : ℕ) (ω : Ω) : Block N :=
  Matrix.of fun i j => spec h N ω (i,j)

theorem moments (c : CPDual h N) :
    ∑ j, c.weight j • spectral h N (c.freq j) =
      ∑ i, vecMulVec (column c i) (column c i) := by
  ext i j
  have pick (f : Idx N → Idx N → ℝ) :
      (∑ k, ∑ l, (Matrix.single i j (1:ℝ)) k l * f k l) = f i j := by
    rw [sum_eq_single i]
    · rw [sum_eq_single j]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    · intro k _ hk
      exact sum_eq_zero fun l _ => by simp [Ne.symm hk]
    · simp
  have m := c.toDual.moment (Matrix.single i j 1)
  have g (k : Fin c.atoms) : full (Matrix.single i j 1) (c.toDual.y k) (c.toDual.x k) =
      column c k i * column c k j := by
    rw [column_eq,full,quad_sum]
    rw [pick,Real.inner_apply,mul_comm]
  have w (ω : Ω) : density (Matrix.single i j 1) (wave h N ω) = spec h N ω (i,j) := by
    unfold density;rw [pick];rfl
  change (∑ k : Fin c.atoms, full (Matrix.single i j 1) (c.toDual.y k) (c.toDual.x k)) =
    ∑ k, c.weight k * density (Matrix.single i j 1) (wave h N (c.freq k)) at m
  simp only [w] at m
  rw [Matrix.sum_apply,Matrix.sum_apply]
  exact m.symm.trans (sum_congr rfl fun k _ => g k)

theorem both_types (hn : 0 < N) (c : CPDual h N) : 0 < c.atoms ∧ 0 < c.bands := by
  have f : 0 < c.bands := by
    by_contra! he
    have : IsEmpty (Fin c.bands) := ⟨fun i => (not_lt_of_ge (he.trans (Nat.zero_le i.val))) i.isLt⟩
    simpa using c.prob
  refine ⟨?_,f⟩
  by_contra! he
  have : IsEmpty (Fin c.atoms) := ⟨fun i => (not_lt_of_ge (he.trans (Nat.zero_le i.val))) i.isLt⟩
  let i : Idx N := Sum.inl ⟨0,hn⟩
  have diag (ω : Ω) : spectral h N ω i i = 1 := by
    change ⟪wave h N ω i,wave h N ω i⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq]
    simp [wave,i,freqWindow,norm_pow,phase_norm]
  have m := congrArg (fun A : Block N => A i i) (moments c)
  simp [Matrix.sum_apply,diag,c.prob] at m

/-- Exactly one side holds. The additional conjunct provides the
Carathéodory bound and the literal two matrix equalities of Theorem 3. -/
theorem theorem3 (hh : Summable fun i => ‖h i‖) (hc : IsCompact S) (hs : S.Nonempty)
    (hn : 0 < N) :
    (¬ Primal h N S ↔ Feasible h N S) ∧
    (¬ Primal h N S → ∃ c : CPDual h N, (∀ j, c.freq j ∈ S) ∧
      c.atoms + c.bands ≤ N * (2*N + 1) + 1 ∧ 0 < c.atoms ∧ 0 < c.bands ∧
      (∀ j, 0 < c.weight j) ∧ (∀ i, c.u i ≠ 0) ∧
      (∀ σ, CP (block c σ)) ∧ (∀ i, graphOK (column c i) ∧ column c i ≠ 0) ∧
      (∑ j, c.weight j • spectral h N (c.freq j)) =
        ∑ σ, transfer σ * block c σ * (transfer σ)ᵀ ∧
      (∑ σ, transfer σ * block c σ * (transfer σ)ᵀ) =
        ∑ i, vecMulVec (column c i) (column c i)) := by
  refine ⟨compact_iff hh hc hs,fun hp => ?_⟩
  obtain ⟨c,hw,hb,hw',hu,hz⟩ := atom_bound hh hc hs ((compact_iff hh hc hs).mp hp)
  obtain ⟨ha,hf⟩ := both_types hn c
  exact ⟨c,hw,hb,ha,hf,hw',hu,block_cp c,fun i => ⟨column_graph c i,hz i⟩,(moments c).trans (grouped c).symm,grouped c⟩

/-- Full circle. Different lengths may use different measures and columns. -/
theorem no_gain_iff_small {κ : ℝ} (hk : 0 < κ) (h0 : h 0 = 0)
    (hh : Summable fun i => ‖h i‖) :
    ¬ Physical h κ ↔ ∀ n : ℕ, 0 < n → Small (κ • h) n Set.univ := by
  have eq := (equivalence hk h0 hh).2.2.2
  rw [eq.1,eq.2]
  have hs : Summable fun i => ‖(κ • h) i‖ := by
    simpa only [Pi.smul_apply,norm_smul] using hh.mul_left ‖κ‖
  constructor
  · intro h n hn
    obtain ⟨c⟩ := h n hn
    exact atom_bound hs isCompact_univ Set.univ_nonempty ⟨c,fun _ => Set.mem_univ _⟩
  intro h n hn
  obtain ⟨c,_⟩ := h n hn
  exact ⟨c⟩

end DiscreteIQC.IO.Recovery.Compact
