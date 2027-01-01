import DelayConvention

/-! Exact reindexing between chronological windows and delay windows.
The two blocks are reversed separately. The origin keeps label zero. -/
noncomputable section
namespace DiscreteIQC.IO.Recovery.Convention
open OZF Finset
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 1200000
variable {N M p : ℕ} {h : Sig} {S : Set Ω}

def delay (ω : Ω) (i : Fin N) : ℂ := phase ω ^ i.val

theorem delay_exp (θ : ℝ) (i : Fin N) :
    delay (θ : Ω) i = Complex.exp (-Complex.I * (θ : ℂ) * i.val) := by
  rw [delay,phase_exp,← Complex.exp_nat_mul,mul_comm (i.val : ℂ)]

theorem delay_rev (ω : Ω) (i : Fin N) : delay ω i.rev = last ω i := by
  simp [delay,last,delays,Fin.val_rev]
  rw [show N - (i.val + 1) = N - 1 - i.val by omega]

theorem reverse_fourier (ω : Ω) (i : Fin N) :
    delay ω i.rev = shift N ω * first ω i := by
  rw [delay_rev,change_origin]

/-- Apply reversal to both the y and the x coordinates. -/
def revBlocks (N : ℕ) : Equiv.Perm (Idx N) :=
  Equiv.sumCongr Fin.revPerm Fin.revPerm

@[simp] theorem revBlocks_inl (i : Fin N) : revBlocks N (.inl i) = .inl i.rev := rfl
@[simp] theorem revBlocks_inr (i : Fin N) : revBlocks N (.inr i) = .inr i.rev := rfl
@[simp] theorem revBlocks_twice (i : Idx N) : revBlocks N (revBlocks N i) = i := by
  cases i <;> simp

/-- Congruence by the block reversal permutation matrix, entrywise. -/
def flipMat (P : Block N) : Block N :=
  Matrix.of fun i j => P (revBlocks N i) (revBlocks N j)

@[simp] theorem flip_twice (P : Block N) : flipMat (flipMat P) = P := by
  ext i j; simp [flipMat]

theorem flip_symm {P : Block N} (hp : P.transpose = P) :
    (flipMat P).transpose = flipMat P := congrArg flipMat hp

theorem rev_sum (f : Idx N → Idx N → ℝ) :
    (∑ i, ∑ j, f (revBlocks N i) (revBlocks N j)) = ∑ i, ∑ j, f i j := by
  calc
    _ = ∑ i, ∑ j, f (revBlocks N i) j := by
      exact sum_congr rfl fun i _ => Equiv.sum_comp (revBlocks N) (f (revBlocks N i))
    _ = _ := Equiv.sum_comp (revBlocks N) (fun i => ∑ j, f i j)

theorem quad_rev (P : Block N) (z : Column N) :
    quad (flipMat P) (z ∘ revBlocks N) = quad P z := by
  rw [quad_sum,quad_sum]
  exact rev_sum (fun i j => P i j * ⟪z i,z j⟫_ℝ)

theorem full_rev (P : Block N) (y x : Vec N) :
    full (flipMat P) (y ∘ Fin.rev) (x ∘ Fin.rev) = full P y x := by
  have e : Sum.elim (y ∘ Fin.rev) (x ∘ Fin.rev) =
      (Sum.elim y x) ∘ revBlocks N := by funext i; cases i <;> rfl
  rw [full,e,quad_rev]; rfl

def anchoredRev (N : ℕ) : Fin (N+1) → Fin (N+1) :=
  Fin.cases 0 (fun i => i.rev.succ)

theorem anchor_rev (y : Vec N) (i : Fin (N+1)) :
    anchor (y ∘ Fin.rev) i = anchor y (anchoredRev N i) := by
  cases i using Fin.cases <;> simp [anchoredRev]

theorem reverse_K {y x : Vec N} (hg : K y x) : K (y ∘ Fin.rev) (x ∘ Fin.rev) := by
  intro i j
  simp only [anchor_rev]
  exact hg _ _

theorem cert_flip {P : Block N} (hp : Certificate P) : Certificate (flipMat P) := by
  apply (full_iff _).mp
  intro y x hk
  have a := (full_iff P).mpr hp _ _ (reverse_K hk)
  rw [← full_rev P (y ∘ Fin.rev) (x ∘ Fin.rev)] at a
  simpa [Function.comp_def] using a

theorem certificate_iff (P : Block N) : Certificate (flipMat P) ↔ Certificate P :=
  ⟨fun hc => by simpa using cert_flip hc, cert_flip⟩

theorem density_rev (P : Block N) (z : Idx N → ℂ) :
    density (flipMat P) (z ∘ revBlocks N) = density P z :=
  rev_sum (fun i j => P i j * ⟪z i,z j⟫_ℝ)

theorem stack_rev (ω : Ω) (y x : ℂ) :
    stack (N:=N) (delay ω) y x ∘ revBlocks N = stack (last ω) y x := by
  funext i; cases i <;> simp [stack,delay_rev]

theorem delay_value (P : Block N) (ω : Ω) (y x : ℂ) :
    density (flipMat P) (stack (delay ω) y x) = density P (stack (first ω) y x) := by
  rw [← value, ← stack_rev, ← density_rev (flipMat P) (stack (delay ω) y x),flip_twice]

theorem anchoredRev_twice (i : Fin (N+1)) : anchoredRev N (anchoredRev N i) = i := by
  cases i using Fin.cases <;> simp [anchoredRev]

def revOrder (σ : OZF.Order N) : OZF.Order N :=
  σ.trans ⟨anchoredRev N, anchoredRev N, anchoredRev_twice, anchoredRev_twice⟩

@[simp] theorem revOrder_twice (σ : OZF.Order N) : revOrder (revOrder σ) = σ := by
  ext i
  exact congrArg Fin.val (anchoredRev_twice (σ i))

theorem rev_gaps (σ : OZF.Order N) (y : Vec N) :
    gaps (revOrder σ) (y ∘ Fin.rev) = gaps σ y := by
  funext i
  simp only [gaps,anchor_rev,revOrder,Equiv.trans_apply,Equiv.coe_fn_mk,anchoredRev_twice]

theorem rev_lift (σ : OZF.Order N) (y : Vec N) :
    lift (revOrder σ) y = lift σ y ∘ Fin.rev := by
  funext i
  have e : L (revOrder σ) i = L σ i.rev := by
    funext j; simp [L,revOrder,anchoredRev]
  exact congrArg (fun row => row ⬝ᵥ y) e

theorem rev_transfer (σ : OZF.Order N) (P : Block N) (z : Column N) :
    quad ((transfer (revOrder σ)).transpose * flipMat P * transfer (revOrder σ)) z =
    quad ((transfer σ).transpose * P * transfer σ) z := by
  rw [congruence,congruence,rev_lift,rev_lift,full_rev]

def delayWave (h : Sig) (N : ℕ) (ω : Ω) :=
  stack (N:=N) (delay ω) 1 (H h ω 1 - 1)

def delaySpectral (h : Sig) (N : ℕ) (ω : Ω) : Block N :=
  Matrix.of fun i j => ⟪delayWave h N ω i,delayWave h N ω j⟫_ℝ

theorem spectral_congruence (h : Sig) (N : ℕ) (ω : Ω) :
    flipMat (delaySpectral h N ω) = Compact.spectral h N ω := by
  have e : delayWave h N ω ∘ revBlocks N = wave h N ω := stack_rev ω 1 (H h ω 1 - 1)
  ext i j
  exact congrArg₂ (inner ℝ) (congrFun e i) (congrFun e j)

theorem head_is_suffix (le : M ≤ N) (i : Fin M) :
    (i.castLE le).rev = suffixIndex le i.rev := by
  ext; simp [suffixIndex]; omega

theorem head_spectral (le : M ≤ N) (ω : Ω) (i j : Idx M) :
    let f : Idx M → Idx N := Sum.map (Fin.castLE le) (Fin.castLE le)
    delaySpectral h N ω (f i) (f j) = delaySpectral h M ω i j := by
  cases i <;> cases j <;> rfl

/-- The fixed multiplier test, in physical (unnormalised) coordinates. -/
theorem delay_FDI (P : Block N) (G : Ω → ℂ) (α ε : ℝ) :
    (∀ ω ∈ S, density (flipMat P) (stack (delay ω) 1 (G ω - α)) ≤ -ε) ↔
    (∀ ω ∈ S, density P (stack (last ω) 1 (G ω - α)) ≤ -ε) := by
  simp only [delay_value,value]

def delayPrimal (h : Sig) (N : ℕ) (S : Set Ω) := ∃ P : Block N,
  P.transpose = P ∧ Certificate P ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ ω ∈ S, density P (delayWave h N ω) ≤ -ε

theorem delay_primal_iff : delayPrimal h N S ↔ Compact.Primal h N S := by
  rw [← primal_iff]
  constructor
  · rintro ⟨P,hp,hc,ε,he,b⟩
    refine ⟨flipMat P,flip_symm hp,cert_flip hc,ε,he,fun ω hw => ?_⟩
    rw [oldWave,← delay_value (flipMat P),flip_twice]; exact b ω hw
  · rintro ⟨P,hp,hc,ε,he,b⟩
    exact ⟨flipMat P,flip_symm hp,cert_flip hc,ε,he,fun ω hw => by
      rw [delayWave,delay_value]; exact b ω hw⟩

/-- A dual certificate in delay order. Nonnegative gaps retain rank order. -/
structure DelayCP (h : Sig) (N : ℕ) where
  atoms : ℕ
  perm : Fin atoms → OZF.Order N
  u : Fin atoms → Idx N → ℝ
  nonneg : ∀ j, 0 ≤ u j
  bands : ℕ
  freq : Fin bands → Ω
  weight : Fin bands → ℝ
  pos : ∀ j, 0 ≤ weight j
  prob : ∑ j, weight j = 1
  moment : ∀ P : Block N,
    (∑ j, quad ((transfer (perm j)).transpose * P * transfer (perm j)) (u j)) =
      ∑ k, weight k * density P (delayWave h N (freq k))

def toDelay (c : OldCP h N) : DelayCP h N := by
  refine ⟨c.atoms,fun i => revOrder (c.perm i),c.u,c.nonneg,c.bands,c.freq,c.weight,c.pos,c.prob,fun P => ?_⟩
  have a := c.moment (flipMat P)
  simp only [oldWave, ← delay_value (flipMat P), flip_twice] at a
  refine Eq.trans ?_ a
  apply sum_congr rfl
  intro i _
  simpa only [flip_twice] using rev_transfer (c.perm i) (flipMat P) (c.u i)

def fromDelay (c : DelayCP h N) : OldCP h N := by
  refine ⟨c.atoms,fun i => revOrder (c.perm i),c.u,c.nonneg,c.bands,c.freq,c.weight,c.pos,c.prob,fun P => ?_⟩
  have a := c.moment (flipMat P)
  simp only [delayWave,delay_value] at a
  refine Eq.trans ?_ a
  apply sum_congr rfl
  intro i _
  simpa only [flip_twice] using rev_transfer (c.perm i) (flipMat P) (c.u i)

def delayFeasible (h : Sig) (N : ℕ) (S : Set Ω) :=
  ∃ c : DelayCP h N, ∀ j, c.freq j ∈ S

theorem delay_dual_iff : delayFeasible h N S ↔ Compact.Feasible h N S := by
  rw [← dual_iff]
  exact ⟨fun ⟨c,hc⟩ => ⟨fromDelay c,hc⟩,fun ⟨c,hc⟩ => ⟨toDelay c,hc⟩⟩

theorem delay_alternative (hh : Summable fun i => ‖h i‖) (hc : IsCompact S) (hs : S.Nonempty) :
    ¬ delayPrimal h N S ↔ delayFeasible h N S := by
  rw [delay_primal_iff,delay_dual_iff]
  exact Compact.compact_iff hh hc hs

theorem delay_periodic [NeZero p] (hh : Summable fun i => ‖h i‖)
    {k : ℝ} (hk : 0 < k) (le : p ≤ N) :
    (∃ c : DelayCP (k • h) N, ∀ j, ∃ m : Fin p, c.freq j = Grid.grid m) ↔
      Grid.Solution h hh p k := by
  rw [← periodic hh hk le]
  exact ⟨fun ⟨c,hc⟩ => ⟨fromDelay c,hc⟩,fun ⟨c,hc⟩ => ⟨toDelay c,hc⟩⟩

/-- In the paper the OZF cross term has y on the left. The chronological
convention has x on the left, so transpose before reversing the two indices. -/
def delayCross (A : Mat N) : Mat N := Matrix.of fun i j => A j.rev i.rev

theorem symbol_conj (A : Mat N) (ω : Ω) :
    symbol Fin.val (delayCross A) ω = conj (symbol (delays N) A ω) := by
  unfold symbol
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N))]
  simp only [map_sum]
  rw [sum_comm (f := fun i j =>
    conj ((A i j : ℂ) * conj (phase ω ^ delays N i) * phase ω ^ delays N j))]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N))]
  apply sum_congr rfl
  intro j _
  have h (a : Fin N) : a.rev.val = delays N a := by
    rw [Fin.val_rev,delays]
    omega
  simp only [Fin.revPerm_apply,delayCross,Matrix.of_apply,Fin.rev_rev,h,map_mul,
    starRingEnd_self_apply,Complex.conj_ofReal]
  ring
end DiscreteIQC.IO.Recovery.Convention
end
