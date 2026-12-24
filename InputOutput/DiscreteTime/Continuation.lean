module

public import Std

/-! Discrete-time soft IQC proof, continuation part.
Use X = real vectors, R = real numbers, sq x = ‖x‖².
The first N samples are indexed by 0,...,N-1. -/
@[expose] public section
namespace DiscreteIQC
abbrev Signal (X : Type) := Nat → X
variable {X R : Type} [Zero X]

def cut (N : Nat) (x : Signal X) : Signal X :=
  fun i => if i < N then x i else 0

def Causal (F : Signal X → Signal X) : Prop :=
  ∀ N x, cut N (F (cut N x)) = cut N (F x)

structure WellPosed (A : Signal X → Signal X) where
  solve : Signal X → Signal X
  left : ∀ x, solve (A x) = x
  right : ∀ u, A (solve u) = u
  causal : Causal solve

variable [Zero R] [Add R] [LE R] [Std.IsPreorder R]

structure Energy (X R : Type) [Zero X] [Zero R] [Add R] [LE R] where
  sq : X → R
  zero_cost : ∀ a : R, a + sq 0 = a
  grows : ∀ (a : R) x, a ≤ a + sq x

variable (E : Energy X R)

def en (x : Signal X) : Nat → R
  | 0 => 0
  | n+1 => en x n + E.sq (x n)

def BoundedBy (x : Signal X) (b : R) := ∀ n, en E x n ≤ b
def FiniteEnergy (x : Signal X) := ∃ b, BoundedBy E x b

omit [Std.IsPreorder R] in
theorem en_cut (x : Signal X) (N n : Nat) :
    en E (cut N x) n = en E x (min n N) := by
  induction n with
  | zero => simp [en]
  | succ n ih =>
    rw [en, ih]
    by_cases h : n < N
    · rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.min_eq_left h]
      simp [en, cut, h]
    · have he : N ≤ n := Nat.le_of_not_lt h
      rw [Nat.min_eq_right he, Nat.min_eq_right (Nat.le.step he)]
      simp [cut, h, E.zero_cost]

theorem en_mono (x : Signal X) {i j : Nat} (h : i ≤ j) :
    en E x i ≤ en E x j := by
  induction h with
  | refl => exact Std.le_refl _
  | step h ih => exact Std.le_trans ih (E.grows _ _)

theorem cut_bound (x : Signal X) (N : Nat) :
    BoundedBy E (cut N x) (en E x N) := by
  intro n
  rw [en_cut]
  exact en_mono E x (Nat.min_le_right _ _)

/-- Estimate only on finite-energy trajectories, as obtained by separation.
For a norm gain c take K b = c² * b. -/
def Estimate (A : Signal X → Signal X) (K : R → R) :=
  ∀ x, FiniteEnergy E x → ∀ b, BoundedBy E (A x) b → BoundedBy E x (K b)

def Preserves (F : Signal X → Signal X) :=
  ∀ u, FiniteEnergy E u → FiniteEnergy E (F u)

def PrefixBound (A : Signal X → Signal X) (K : R → R) :=
  ∀ x N, en E x N ≤ K (en E (A x) N)

/-- Truncate the residual, then solve. No finite-horizon IQC is used. -/
theorem lift_estimate {A : Signal X → Signal X} (p : WellPosed A)
    {K : R → R} (est : Estimate E A K) (stable : Preserves E p.solve) :
    PrefixBound E A K := by
  intro x N
  let u := cut N (A x)
  have hu : BoundedBy E u (en E (A x) N) := cut_bound E (A x) N
  have hx := est (p.solve u) (stable u ⟨_, hu⟩) (en E (A x) N)
    (by rw [p.right]; exact hu) N
  have he : cut N (p.solve u) = cut N x := by
    unfold u
    rw [p.causal, p.left]
  have eq := congrArg (fun z => en E z N) he
  simp only [en_cut, Nat.min_self] at eq
  rw [← eq]
  exact hx

theorem preserves_of_prefix {A : Signal X → Signal X} (p : WellPosed A)
    {L : R → R} (mono : ∀ a b, a ≤ b → L a ≤ L b)
    (h : PrefixBound E A L) : Preserves E p.solve := by
  rintro u ⟨b, hb⟩
  refine ⟨L b, ?_⟩
  intro n
  have he := h (p.solve u) n
  rw [p.right] at he
  exact Std.le_trans he (mono _ _ (hb n))

/-- For M > 0 use A k = I - (min k M / M) GΔ, clamping after M. The local comparison step is a
hypothesis to be derived separately from the gain and grid spacing.
The final bound recovers K, avoiding accumulation of L over the grid. -/
theorem continuation (M : Nat) (A : Nat → Signal X → Signal X)
    (p : ∀ k, WellPosed (A k)) (base : ∀ x, A 0 x = x)
    (K L : R → R) (mono : ∀ a b, a ≤ b → L a ≤ L b)
    (est : ∀ k, k ≤ M → Estimate E (A k) K)
    (step : ∀ k, k < M → ∀ x N,
      en E x N ≤ K (en E (A k x) N) →
      en E x N ≤ L (en E (A (k+1) x) N)) :
    Preserves E (p M).solve ∧ PrefixBound E (A M) K := by
  have allStable : ∀ k, k ≤ M → Preserves E (p k).solve := by
    intro k
    induction k with
    | zero =>
      intro _ u hu
      have h := (p 0).left u
      rw [base] at h
      rw [h]
      exact hu
    | succ k ih =>
      intro hk
      have le := Nat.le_of_succ_le hk
      have bound := lift_estimate E (p k) (est k le) (ih le)
      exact preserves_of_prefix E (p (k+1)) mono
        (fun x N => step k hk x N (bound x N))
  have hs := allStable M (Nat.le_refl M)
  exact ⟨hs, lift_estimate E (p M) (est M (Nat.le_refl M)) hs⟩

/-- A sufficient local energy comparison. With real squared energies use
K b = c² b and L b = 4 c² b. For residuals r and s at adjacent points,
‖r‖² ≤ 2 ‖s‖² + 2 ‖r-s‖² gives the required comparison when
2 c gain(GΔ) ≤ M. All norms in this comparison are on the first N samples.
The order laws below hold for the real numbers. -/
theorem continuation_of_energy_comparison
    (M : Nat) (A : Nat → Signal X → Signal X)
    (p : ∀ k, WellPosed (A k)) (base : ∀ x, A 0 x = x)
    (K L : R → R) (mono : ∀ a b, a ≤ b → L a ≤ L b)
    (doubleMono : ∀ a b : R, a ≤ b → a + a ≤ b + b)
    (cancel : ∀ a b : R, a + a ≤ b + a → a ≤ b)
    (est : ∀ k, k ≤ M → Estimate E (A k) K)
    (compareEnergy : ∀ k, k < M → ∀ x N,
      K (en E (A k x) N) + K (en E (A k x) N) ≤
        L (en E (A (k+1) x) N) + en E x N) :
    Preserves E (p M).solve ∧ PrefixBound E (A M) K := by
  apply continuation E M A p base K L mono est
  intro k hk x N h
  exact cancel _ _ (Std.le_trans (doubleMono _ _ h) (compareEnergy k hk x N))

end DiscreteIQC
