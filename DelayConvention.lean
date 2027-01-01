import Theorem3
import DualHierarchy
noncomputable section
namespace DiscreteIQC.IO.Recovery.Convention
open OZF Finset
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 1600000
variable {N M p : ℕ} {h : Sig} {S : Set Ω}

/-- Index zero is the oldest sample in both conventions. -/
def first (ω : Ω) (i : Fin N) : ℂ := conj (phase ω ^ i.val)
def last (ω : Ω) (i : Fin N) : ℂ := phase ω ^ delays N i
def shift (N : ℕ) (ω : Ω) : ℂ := phase ω ^ (N-1)

theorem first_exp (θ : ℝ) (i : Fin N) :
    first (θ : Ω) i = Complex.exp (Complex.I * (θ : ℂ) * i.val) := by
  rw [first,phase_exp,← Complex.exp_nat_mul,← Complex.exp_conj]
  congr 1
  simp
  ring

theorem last_exp (θ : ℝ) (i : Fin N) :
    last (θ : Ω) i =
      Complex.exp (-Complex.I * (θ : ℂ) * ((N-1-i.val : ℕ) : ℂ)) := by
  rw [last,delays,phase_exp,← Complex.exp_nat_mul,mul_comm ((N-1-i.val : ℕ) : ℂ)]

theorem unit (N : ℕ) (ω : Ω) : ‖shift N ω‖ = 1 := by
  simp [shift,norm_pow,phase_norm]

theorem cancel (z : ℂ) (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  norm_num

theorem change_origin (ω : Ω) (i : Fin N) :
    last ω i = shift N ω * first ω i := by
  have a : phase ω ^ (N-1) = phase ω ^ delays N i * phase ω ^ i.val := by
    rw [← pow_add,show delays N i + i.val = N-1 by unfold delays; omega]
  rw [last,shift,first,a,mul_assoc,cancel _ (by simp [norm_pow,phase_norm]),mul_one]

def stack (s : Fin N → ℂ) (y x : ℂ) : Idx N → ℂ :=
  Sum.elim (fun i => s i * y) (fun i => s i * x)

theorem stack_change (ω : Ω) (y x : ℂ) (i : Idx N) :
    stack (last ω) y x i = shift N ω * stack (first ω) y x i := by
  cases i <;> simp [stack,change_origin,mul_assoc]

theorem outer_entry (ω : Ω) (y x : ℂ) (i j : Idx N) :
    stack (last ω) y x i * conj (stack (last ω) y x j) =
    stack (first ω) y x i * conj (stack (first ω) y x j) := by
  rw [stack_change,stack_change,map_mul,mul_mul_mul_comm,cancel _ (unit N ω),one_mul]

theorem gram (ω : Ω) (y x : ℂ) (i j : Idx N) :
    ⟪stack (last ω) y x i,stack (last ω) y x j⟫_ℝ =
    ⟪stack (first ω) y x i,stack (first ω) y x j⟫_ℝ := by
  exact congrArg Complex.re (outer_entry ω y x j i)

theorem value (P : Block N) (ω : Ω) (y x : ℂ) :
    density P (stack (last ω) y x) = density P (stack (first ω) y x) := by
  simp only [density,gram]

/-- Physical graph, any real reciprocal slope and any complex response. -/
theorem paper_FDI (P : Block N) (G : Ω → ℂ) (α ε : ℝ) :
    (∀ ω ∈ S, density P (stack (first ω) 1 (G ω - α)) ≤ -ε) ↔
    (∀ ω ∈ S, density P (stack (last ω) 1 (G ω - α)) ≤ -ε) := by
  simp only [value]

theorem symbol_eq (A : Mat N) (ω : Ω) :
    symbol (delays N) A ω =
      ∑ i, ∑ j, (A i j : ℂ) * conj (first ω i) * first ω j := by
  unfold symbol
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change (A i j : ℂ) * conj (last ω i) * last ω j = _
  rw [change_origin,change_origin,map_mul]
  linear_combination (A i j : ℂ) * conj (first ω i) * first ω j * cancel _ (unit N ω)

theorem strict_iff (P : Block N) (G : Response) (ε : ℝ) :
    (∀ᵐ ω ∂μ, ∀ u : ℂ, density P (stack (first ω) u (G ω u - u)) ≤ -ε * ‖u‖^2) ↔
    StrictFDI (delays N) P G ε := by
  change _ ↔ ∀ᵐ ω ∂μ, ∀ u : ℂ, density P (stack (last ω) u (G ω u - u)) ≤ -ε * ‖u‖^2
  simp only [value]

def oldWave (h : Sig) (N : ℕ) (ω : Ω) := stack (N:=N) (first ω) 1 (H h ω 1 - 1)
def oldSpectral (h : Sig) (N : ℕ) (ω : Ω) : Block N :=
  Matrix.of fun i j => ⟪oldWave h N ω i,oldWave h N ω j⟫_ℝ

theorem density_eq (P : Block N) (ω : Ω) :
    density P (wave h N ω) = density P (oldWave h N ω) :=
  value P ω 1 (H h ω 1 - 1)

theorem spectral_eq (h : Sig) (N : ℕ) (ω : Ω) :
    Compact.spectral h N ω = oldSpectral h N ω := by
  ext i j
  exact gram ω 1 (H h ω 1 - 1) i j

theorem moment_eq {r : ℕ} (h : Sig) (N : ℕ) (w : Fin r → ℝ) (ω : Fin r → Ω) :
    (∑ j, w j • Compact.spectral h N (ω j)) =
      ∑ j, w j • oldSpectral h N (ω j) := by simp only [spectral_eq]

def oldPrimal (h : Sig) (N : ℕ) (S : Set Ω) := ∃ P : Block N,
  P.transpose = P ∧ Certificate P ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ ω ∈ S, density P (oldWave h N ω) ≤ -ε

theorem primal_iff : oldPrimal h N S ↔ Compact.Primal h N S := by
  simp only [oldPrimal,Compact.Primal,density_eq]

/-- Same CP records, with only the frequency expression replaced. -/
structure OldCP (h : Sig) (N : ℕ) where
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
      ∑ k, weight k * density P (oldWave h N (freq k))

def forward (c : OldCP h N) : CPDual h N := by
  refine ⟨c.atoms,c.perm,c.u,c.nonneg,c.bands,c.freq,c.weight,c.pos,c.prob,fun P => ?_⟩
  rw [c.moment]
  exact sum_congr rfl fun j _ => congrArg (c.weight j * ·) (density_eq (h:=h) P (c.freq j)).symm

def backward (c : CPDual h N) : OldCP h N := by
  refine ⟨c.atoms,c.perm,c.u,c.nonneg,c.bands,c.freq,c.weight,c.pos,c.prob,fun P => ?_⟩
  rw [c.moment]
  exact sum_congr rfl fun j _ => congrArg (c.weight j * ·) (density_eq (h:=h) P (c.freq j))

def cpEquiv (h : Sig) (N : ℕ) : OldCP h N ≃ CPDual h N where
  toFun := forward
  invFun := backward
  left_inv _ := rfl
  right_inv _ := rfl

theorem unchanged (c : OldCP h N) :
    (forward c).atoms = c.atoms ∧ (forward c).perm = c.perm ∧ (forward c).u = c.u ∧
    (forward c).bands = c.bands ∧ (forward c).freq = c.freq ∧ (forward c).weight = c.weight :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def oldFeasible (h : Sig) (N : ℕ) (S : Set Ω) :=
  ∃ c : OldCP h N, ∀ j, c.freq j ∈ S

theorem dual_iff : oldFeasible h N S ↔ Compact.Feasible h N S :=
  ⟨fun ⟨c,hc⟩ => ⟨forward c,hc⟩,fun ⟨c,hc⟩ => ⟨backward c,hc⟩⟩

theorem alternative (hh : Summable fun i => ‖h i‖) (hc : IsCompact S) (hs : S.Nonempty) :
    ¬ oldPrimal h N S ↔ oldFeasible h N S := by
  rw [primal_iff,dual_iff]
  exact Compact.compact_iff hh hc hs

def oldGrid (h : Sig) (p N : ℕ) :=
  ∃ c : OldCP h N, ∀ j, ∃ m : Fin p, c.freq j = Grid.grid m

theorem grid_iff : oldGrid h p N ↔ Grid.Supported h p N :=
  ⟨fun ⟨c,hc⟩ => ⟨forward c,hc⟩,fun ⟨c,hc⟩ => ⟨backward c,hc⟩⟩

theorem periodic [NeZero p] (hh : Summable fun i => ‖h i‖)
    {k : ℝ} (hk : 0 < k) (le : p ≤ N) :
    oldGrid (k • h) p N ↔ Grid.Solution h hh p k :=
  grid_iff.trans (Grid.beyond_solution hh hk le)

theorem suffix (le : M ≤ N) (ω : Ω) (i : Fin M) :
    last ω (suffixIndex le i) = last ω i := by
  rw [last,last,suffix_delay]

theorem project (le : M ≤ N) (ω : Ω) (i j : Idx M) :
    oldSpectral h N ω (channels le i) (channels le j) = oldSpectral h M ω i j := by
  rw [← spectral_eq,← spectral_eq]
  simp only [Compact.spectral,Matrix.of_apply,spec,suffix_wave]

theorem hierarchy (le : M ≤ N) : oldFeasible h N S → oldFeasible h M S :=
  fun c => dual_iff.mpr (onSet_antitone le (dual_iff.mp c))

/-- At a grid point the length-p delay column differs from the
first-sample Fourier column by the conjugate of one delay. -/
theorem grid_shift [NeZero p] (m : Fin p) :
    shift p (Grid.grid m) = conj (phase (Grid.grid m)) := by
  have e : shift p (Grid.grid m) * phase (Grid.grid m) = 1 := by
    rw [shift,← pow_succ, Nat.sub_add_cancel (NeZero.pos p),Grid.unity]
  calc
    _ = shift p (Grid.grid m) * (phase (Grid.grid m) * conj (phase (Grid.grid m))) := by
      rw [cancel _ (phase_norm _),mul_one]
    _ = _ := by rw [← mul_assoc,e,one_mul]

theorem grid_vector [NeZero p] (m i : Fin p) :
    Grid.tone m i = conj (phase (Grid.grid m)) * first (Grid.grid m) i := by
  change last (Grid.grid m) i = _
  rw [change_origin,grid_shift]

/-- Same Fourier powers in the periodic moment identity, including N > p. -/
theorem periodic_moments [NeZero p] (hh : Summable fun j => ‖h j‖)
    {y x : Vec p} (e : y+x = Periodic.circ h hh p y) (P : Block N) :
    (p:ℝ) * ∑ t, full P (Grid.trail y N t) (Grid.trail x N t) =
    ∑ m, ‖Grid.ft y m‖^2 * density P (oldWave h N (Grid.grid m)) := by
  simpa only [density_eq] using Grid.stationary hh e P

theorem old_window_iff :
    (∃ P : Block N, P.transpose = P ∧ Certificate P ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ ω, density P (oldWave h N ω) ≤ -ε) ↔ WindowTest h N := by
  simp only [WindowTest,density_eq]

theorem same_bound (hh : Summable fun i => ‖h i‖) (hc : IsCompact S) (hs : S.Nonempty)
    (hd : oldFeasible h N S) :
    ∃ c : OldCP h N, (∀ j, c.freq j ∈ S) ∧ c.atoms + c.bands ≤ Compact.budget N ∧
      (∀ j, 0 < c.weight j) ∧ (∀ i, c.u i ≠ 0) := by
  obtain ⟨c,cs,b,w,u,_⟩ := Compact.atom_bound hh hc hs (dual_iff.mp hd)
  exact ⟨backward c,cs,b,w,u⟩

end DiscreteIQC.IO.Recovery.Convention
end
