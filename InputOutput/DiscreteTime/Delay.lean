module
public import InputOutput.DiscreteTime.Frequency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The unit delay on unrestricted sequences and its frequency response
The first sample of the output is zero. All Fourier series identities are in L².
-/
@[expose] public noncomputable section
namespace DiscreteIQC
open MeasureTheory AddCircle
open scoped Real

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def delay (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Signal X →ₗ[ℝ] Signal X where
  toFun x := fun n => match n with
    | 0 => 0
    | m+1 => x m
  map_add' x y := by funext n; cases n <;> simp
  map_smul' t x := by funext n; cases n <;> simp

@[simp] theorem delay_zero (x : Signal X) : delay X x 0 = 0 := rfl
@[simp] theorem delay_succ (x : Signal X) (n : ℕ) : delay X x (n+1) = x n := rfl

theorem delay_causal (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    IsCausal (delay X) := by
  intro N x
  funext n
  cases n with
  | zero => simp [cut]
  | succ n =>
    by_cases h : n+1 < N
    · simp [cut, h, Nat.lt_of_succ_lt h]
    · simp [cut, h]

theorem delay_energy (x : Signal X) (N : ℕ) :
    en (energy X) (delay X x) (N+1) = en (energy X) x N := by
  induction N with
  | zero => simp [en,energy]
  | succ n ih => rw [en, delay_succ, ih, en]

theorem delay_gain (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    GainSq (delay X) 1 := by
  refine ⟨zero_le_one, fun x N => ?_⟩
  rw [one_mul]
  cases N with
  | zero => exact le_rfl
  | succ n => rw [delay_energy]; exact en_mono _ _ (Nat.le_succ n)

theorem delay_norm (x : Seq₂ X) :
    ‖(delay_gain X).restrict₂ x‖ = ‖x‖ := by
  let y := (delay_gain X).restrict₂ x
  have hy := (bounded_iff_norm y _).mpr (le_refl _)
  apply le_antisymm
  · simpa using (delay_gain X).norm_bound x
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    apply (bounded_iff_norm x _).mp
    intro N
    rw [← delay_energy]
    exact hy (N+1)

/-- Scalar response on the circle. -/
def phase (ω : Ω) : ℂ := fourier (-1) ω

theorem phase_exp (ω : ℝ) :
    phase (ω : Ω) = Complex.exp (-Complex.I * (ω : ℂ)) := by
  unfold phase
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem phase_quarter : phase ((π / 2 : ℝ) : Ω) = -Complex.I := by
  rw [phase_exp]
  refine Eq.trans ?_ Complex.exp_neg_pi_div_two_mul_I
  congr 1
  push_cast
  ring

theorem phase_norm (ω : Ω) : ‖phase ω‖ = 1 := by
  simp [phase, fourier_apply]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem phase_mem (f : Spectrum E) :
    MemLp (fun ω => phase ω • f ω) 2 μ := by
  apply (Lp.memLp f).of_le_mul (c := 1)
  · have hc : Continuous phase := (fourier (-1) : C(Ω,ℂ)).continuous
    exact hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
  · exact Filter.Eventually.of_forall fun ω => by simp [norm_smul, phase_norm]

def rotate (f : Spectrum E) : Spectrum E := (phase_mem f).toLp _

theorem rotate_ae (f : Spectrum E) :
    ⇑(rotate f) =ᵐ[μ] fun ω => phase ω • f ω := (phase_mem f).coeFn_toLp

def phaseMap (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Spectrum E →L[ℂ] Spectrum E :=
  LinearMap.mkContinuous
    ({ toFun := rotate
       map_add' := by
         intro f g
         apply Lp.ext
         filter_upwards [rotate_ae (f+g), Lp.coeFn_add f g, rotate_ae f, rotate_ae g,
           Lp.coeFn_add (rotate f) (rotate g)] with ω a b c d e
         rw [a,b,e,Pi.add_apply,Pi.add_apply,c,d,smul_add]
       map_smul' := by
         intro t f
         apply Lp.ext
         filter_upwards [rotate_ae (t • f), Lp.coeFn_smul t f, rotate_ae f,
           Lp.coeFn_smul t (rotate f)] with ω a b c d
         rw [RingHom.id_apply,a,b,d,Pi.smul_apply,Pi.smul_apply,c,smul_comm] } :
       Spectrum E →ₗ[ℂ] Spectrum E)
    1 (by
      intro f
      change ‖rotate f‖ ≤ _
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [rotate_ae f] with ω h
      rw [h,norm_smul,phase_norm])

theorem phase_wave (n : ℕ) (u : E) :
    phaseMap E (wave n u) = wave (n+1) u := by
  apply Lp.ext
  filter_upwards [rotate_ae (wave n u), wave_ae n u, wave_ae (n+1) u] with ω a b c
  change rotate (wave n u) ω = _
  rw [a,b,c,smul_smul,phase,← fourier_add]
  push_cast
  rw [show (-1:ℤ) + -(n:ℤ) = -((n:ℤ)+1) by ring]

variable [CompleteSpace E] (j : X →ₗᵢ[ℝ] E)

theorem dtft_delay (x : Seq₂ X) :
    dtft j ((delay_gain X).restrict₂ x) = phaseMap E (dtft j x) := by
  have hs := dtft_series j ((delay_gain X).restrict₂ x)
  rw [← hasSum_nat_add_iff' 1] at hs
  have hz : wave 0 (0:E) = 0 := by
    apply Lp.ext
    filter_upwards [wave_ae 0 (0:E)] with ω h
    simp [h]
  change HasSum (fun n => wave (n+1) (j (delay X x (n+1)))) _ at hs
  have ht := (dtft_series j x).mapL (phaseMap E)
  simp only [phase_wave] at ht
  simpa [GainSq.restrict₂, hz] using hs.unique ht

def delayResponse (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ω : Ω) : E →L[ℂ] E := phase ω • ContinuousLinearMap.id ℂ E

theorem delay_represents :
    Represents j j (delay_gain X) (delayResponse E) := by
  intro x
  rw [dtft_delay]
  exact rotate_ae _

end DiscreteIQC
