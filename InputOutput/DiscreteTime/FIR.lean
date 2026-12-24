module
public import InputOutput.DiscreteTime.Delay
import Mathlib.Tactic.Ring

/-! # Finite sums of delayed MIMO gains
The input is Y and the output is X, as in the plant of classical_iqc.
The finite set of tap indices may be sparse or empty.
-/
@[expose] public noncomputable section
namespace DiscreteIQC
open MeasureTheory
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def shift (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    ℕ → Signal Y →ₗ[ℝ] Signal Y
  | 0 => LinearMap.id
  | n+1 => (delay Y).comp (shift Y n)

theorem shift_apply (m : ℕ) (x : Signal Y) (n : ℕ) :
    shift Y m x n = if m ≤ n then x (n-m) else 0 := by
  induction m generalizing n with
  | zero => simp [shift]
  | succ m ih =>
    cases n with
    | zero => simp [shift]
    | succ n => simp [shift, ih]

theorem shift_causal (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (m : ℕ) :
    IsCausal (shift Y m) := by
  induction m with
  | zero => intro N x; funext n; by_cases h : n < N <;> simp [shift,cut,h]
  | succ n ih => exact (delay_causal Y).comp ih

theorem shift_gain (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (m : ℕ) :
    GainSq (shift Y m) 1 := by
  induction m with
  | zero => exact ⟨zero_le_one, fun x N => by simp [shift]⟩
  | succ n ih =>
    have h := (delay_gain Y).comp ih
    rw [one_mul] at h
    exact h

theorem shift_norm (m : ℕ) (x : Seq₂ Y) :
    ‖(shift_gain Y m).restrict₂ x‖ = ‖x‖ := by
  induction m with
  | zero => rfl
  | succ n ih => exact (delay_norm ((shift_gain Y n).restrict₂ x)).trans ih

def tap (A : Y →L[ℝ] X) (m : ℕ) : Signal Y →ₗ[ℝ] Signal X where
  toFun x n := A (shift Y m x n)
  map_add' x y := by funext n; simp
  map_smul' t x := by funext n; simp

def fir (s : Finset ℕ) (A : ℕ → Y →L[ℝ] X) : Signal Y →ₗ[ℝ] Signal X :=
  ∑ m ∈ s, tap (A m) m

theorem fir_apply (s : Finset ℕ) (A : ℕ → Y →L[ℝ] X) (x : Signal Y) (n : ℕ) :
    fir s A x n = ∑ m ∈ s, if m ≤ n then A m (x (n-m)) else 0 := by
  simp [fir, LinearMap.sum_apply, Finset.sum_apply, tap, shift_apply, apply_ite]

theorem fir_causal (s : Finset ℕ) (A : ℕ → Y →L[ℝ] X) : IsCausal (fir s A) := by
  intro N x
  funext n
  by_cases hn : n < N
  · simp only [cut, hn, ↓reduceIte, fir_apply]
    apply Finset.sum_congr rfl
    intro m _
    simp [lt_of_le_of_lt (Nat.sub_le n m) hn]
  · simp [cut, hn]

theorem tap_gain (A : Y →L[ℝ] X) (m : ℕ) : GainSq (tap A m) (‖A‖^2) := by
  refine ⟨sq_nonneg _, fun x N => ?_⟩
  have h := (shift_gain Y m).2 x N
  rw [one_mul] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg ‖A‖))
  rw [en_eq_sum, en_eq_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (shift Y m x n)) 2

def prefix₂ (N : ℕ) (x : Signal X) : Seq₂ X :=
  ⟨cut N x, (finite_iff_mem _).mp ⟨_,cut_bound (energy X) x N⟩⟩

omit [InnerProductSpace ℝ X] in
theorem prefix_sq (N : ℕ) (x : Signal X) :
    ‖prefix₂ N x‖ ^ 2 = en (energy X) x N := by
  apply le_antisymm
  · exact (bounded_iff_norm (prefix₂ N x) _).mp (cut_bound (energy X) x N)
  · have h := (bounded_iff_norm (prefix₂ N x) _).mpr (le_refl _) N
    change en (energy X) (cut N x) N ≤ _ at h
    simpa only [en_cut, Nat.min_self] using h

theorem fir_gain (s : Finset ℕ) (A : ℕ → Y →L[ℝ] X) :
    GainSq (fir s A) ((∑ m ∈ s, ‖A m‖)^2) := by
  refine ⟨sq_nonneg _, fun x N => ?_⟩
  have he : prefix₂ N (fir s A x) = ∑ m ∈ s, prefix₂ N (tap (A m) m x) := by
    apply lp.ext
    rw [lp.coeFn_sum]
    funext n
    by_cases hn : n < N <;>
      simp [prefix₂, cut, hn, fir, LinearMap.sum_apply, Finset.sum_apply]
  rw [← prefix_sq, ← prefix_sq, ← mul_pow, he]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro m _
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, prefix_sq, prefix_sq]
  exact (tap_gain _ _).2 x N

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (j : X →ₗᵢ[ℝ] E) (k : Y →ₗᵢ[ℝ] F)

theorem dtft_shift (m : ℕ) (x : Seq₂ Y) :
    ∀ᵐ ω ∂μ, dtft k ((shift_gain Y m).restrict₂ x) ω =
      phase ω ^ m • dtft k x ω := by
  induction m with
  | zero =>
    change ∀ᵐ ω ∂μ, dtft k x ω = _
    simp
  | succ n ih =>
    let y := (shift_gain Y n).restrict₂ x
    change ∀ᵐ ω ∂μ, dtft k ((delay_gain Y).restrict₂ y) ω = _
    rw [dtft_delay]
    filter_upwards [rotate_ae (dtft k y), ih] with ω hr hi
    change rotate (dtft k y) ω = _
    change dtft k y ω = _ at hi
    rw [hr,hi,smul_smul,pow_succ']

theorem shift_represents (m : ℕ) :
    Represents k k (shift_gain Y m)
      (fun ω => (phase ω)^m • ContinuousLinearMap.id ℂ F) :=
  fun x => dtft_shift k m x

/-- B is the complex action of the time-domain coefficient A.
Compatibility is required only on individual samples. -/
theorem dtft_tap (A : Y →L[ℝ] X) (B : F →L[ℂ] E)
    (compat : ∀ y, B (k y) = j (A y)) (m : ℕ) (x : Seq₂ Y) :
    ∀ᵐ ω ∂μ, dtft j ((tap_gain A m).restrict₂ x) ω =
      phase ω ^ m • B (dtft k x ω) := by
  let y := (shift_gain Y m).restrict₂ x
  let z := (tap_gain A m).restrict₂ x
  have hw (n : ℕ) : B.compLpL 2 μ (wave n (k (y n))) = wave n (j (z n)) := by
    apply Lp.ext
    filter_upwards [B.coeFn_compLp (wave n (k (y n))), wave_ae n (k (y n)),
      wave_ae n (j (z n))] with ω h a b
    change B.compLp (wave n (k (y n))) ω = _
    rw [h,a,b,map_smul,compat]
    rfl
  have hs := (dtft_series k y).mapL (B.compLpL 2 μ)
  simp only [hw] at hs
  have eq := (dtft_series j z).unique hs
  change ∀ᵐ ω ∂μ, dtft j z ω = _
  rw [eq]
  filter_upwards [B.coeFn_compLp (dtft k y), dtft_shift k m x] with ω h hy
  change dtft k y ω = _ at hy
  exact h.trans (by rw [hy, map_smul])

def firResponse (s : Finset ℕ) (B : ℕ → F →L[ℂ] E) (ω : Ω) : F →L[ℂ] E :=
  ∑ m ∈ s, phase ω ^ m • B m

theorem fir_represents (s : Finset ℕ) (A : ℕ → Y →L[ℝ] X) (B : ℕ → F →L[ℂ] E)
    (compat : ∀ m ∈ s, ∀ y, B m (k y) = j (A m y)) :
    Represents j k (fir_gain s A) (firResponse s B) := by
  intro x
  let z := fun m => (tap_gain (A m) m).restrict₂ x
  have hs : (fir_gain s A).restrict₂ x = ∑ m ∈ s, z m := by
    apply lp.ext
    rw [lp.coeFn_sum]
    change fir s A x = _
    rw [fir, LinearMap.sum_apply]
    rfl
  rw [hs, map_sum]
  have hall : ∀ᵐ ω ∂μ, ∀ m ∈ s, dtft j (z m) ω =
      phase ω ^ m • B m (dtft k x ω) :=
    (Filter.eventually_all_finset s).mpr (fun m hm => dtft_tap j k _ _ (compat m hm) m x)
  filter_upwards [hall, Lp.coeFn_finsetSum s (fun m => dtft j (z m))] with ω h hsum
  rw [hsum, Finset.sum_apply, firResponse, sum_apply]
  exact Finset.sum_congr rfl fun m hm => h m hm

theorem phase_pow (ω : ℝ) (m : ℕ) :
    phase (ω : Ω) ^ m = Complex.exp (-Complex.I * (ω : ℂ) * m) := by
  rw [phase_exp, ← Complex.exp_nat_mul, mul_comm ((m : ℕ) : ℂ)]

section MatrixFIR

/-- Coordinatewise inclusion of real samples into their complexification. -/
def embed (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℂ))
  map_add' x y := by apply PiLp.ext; intro i; simp
  map_smul' t x := by apply PiLp.ext; intro i; simp [Complex.real_smul]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp

variable {l m : ℕ}
abbrev RVec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev CVec (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev Coeff (l m : ℕ) := Matrix (Fin l) (Fin m) ℝ

def realTap (A : Coeff l m) : RVec m →L[ℝ] RVec l :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

def complexTap (A : Coeff l m) : CVec m →L[ℂ] CVec l :=
  (Matrix.toEuclideanLin (A.map Complex.ofReal)).toContinuousLinearMap

theorem tap_compat (A : Coeff l m) (x : RVec m) :
    complexTap A (embed m x) = embed l (realTap A x) := by
  apply PiLp.ext
  intro i
  change (∑ r, (A i r : ℂ) * (x r : ℂ)) = ((∑ r, A i r * x r : ℝ) : ℂ)
  simp

variable (s : Finset ℕ) (A : ℕ → Coeff l m)

def matrixFIR := fir s (fun r => realTap (A r))

def matrixResponse := firResponse s (fun r => complexTap (A r))

theorem matrixResponse_apply (ω : ℝ) (b : CVec m) :
    matrixResponse s A (ω : Ω) b =
      ∑ r ∈ s, Complex.exp (-Complex.I * (ω : ℂ) * r) • complexTap (A r) b := by
  simp only [matrixResponse, firResponse, sum_apply, phase_pow, smul_apply]

theorem matrixFIR_causal : IsCausal (matrixFIR s A) := fir_causal _ _

theorem matrixFIR_gain :
    GainSq (matrixFIR s A) ((∑ r ∈ s, ‖realTap (A r)‖)^2) := fir_gain _ _

theorem matrixFIR_represents :
    Represents (embed l) (embed m) (matrixFIR_gain s A) (matrixResponse s A) :=
  fir_represents (embed l) (embed m) s (fun r => realTap (A r))
    (fun r => complexTap (A r)) (fun r _ => tap_compat (A r))

/-- For real rectangular FIR coefficients, the plant gain, causality and
frequency representation follow from the coefficients alone. -/
theorem matrixFIR_iqc {D : Signal (RVec l) → Signal (RVec m)} {d ε : ℝ}
    (P : Multiplier (Blocks (CVec l) (CVec m)))
    (hd : GainSq D d) (cd : IsCausal D) (he : 0 < ε)
    (iqc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v : Seq₂ (RVec l),
      0 ≤ ∫ ω, let z := WithLp.toLp 2
                 (dtft (embed l) v ω, dtft (embed m) (t • hd.restrict₂ v) ω);
               P.density ω z z ∂μ)
    (fdi : ∀ᵐ ω ∂μ, ∀ b : CVec m, let z := WithLp.toLp 2 (matrixResponse s A ω b,b);
                                  P.density ω z z ≤ -ε * ‖b‖^2)
    (wp : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → WellPosed (residual (matrixFIR s A ∘ D) t)) :
    ∃ K : ℝ, Nonempty (ClosedLoop (matrixFIR s A) D K) :=
  classical_iqc (embed l) (embed m) (matrixFIR_gain s A) (matrixResponse s A)
    P hd (matrixFIR_causal s A) cd he (matrixFIR_represents s A) iqc fdi wp

end MatrixFIR
end DiscreteIQC
