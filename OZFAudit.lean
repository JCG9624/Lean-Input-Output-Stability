import InputOutput
/-! Exercises from the copositivity notes and a saturation feedback audit. -/
noncomputable section
namespace OZFAudit
open DiscreteIQC DiscreteIQC.OZF MeasureTheory
open scoped ComplexConjugate

def diff : Mat 3 := !![1,0,0; -1,1,0; 0,-1,1]

example : DHD diff := by
  norm_num [DHD,Fin.sum_univ_succ,diff,Fin.forall_fin_succ]

example : cross diff ![3,-2,1] ![5,-4,2] = 41 := by
  norm_num [cross,diff,Fin.sum_univ_succ]

def sat (s : ℝ) := min 1 (max (-1) s)

theorem slope : Slope sat := by
  refine ⟨by norm_num [sat], ?_, ?_⟩
  · intro a b hab
    exact min_le_min le_rfl (max_le_max le_rfl hab)
  · intro a b hab
    simp only [sat,min_def,max_def]
    split_ifs <;> linarith

def A : ℝ →L[ℝ] ℝ := (1/4:ℝ) • ContinuousLinearMap.id ℝ ℝ
def B : ℂ →L[ℂ] ℂ := (1/4:ℂ) • ContinuousLinearMap.id ℂ ℂ
def plant := tap A 1
def H (ω : Ω) : ℂ →L[ℂ] ℂ := phase ω • B

theorem rep : Represents Complex.ofRealLI Complex.ofRealLI (tap_gain A 1) H := by
  intro v
  simpa only [H,smul_apply,pow_one] using dtft_tap Complex.ofRealLI Complex.ofRealLI A B
    (by intro r; simp [A,B]) 1 v

theorem cg : IsCausal plant := by
  intro N v
  funext n
  by_cases a : n < N
  · simp [cut,a,plant,tap,shift_apply,show n-1 < N by omega]
  · simp [cut,a]

def solve (t : ℝ) (f : Signal ℝ) : Signal ℝ
  | 0 => f 0
  | n+1 => f (n+1) + t * A (sat (solve t f n))

def wp (t : ℝ) : WellPosed (DiscreteIQC.residual (plant ∘ memory sat) t) where
  solve := solve t
  left v := by
    funext n
    induction n with
    | zero => simp [solve,DiscreteIQC.residual,plant,tap,shift]
    | succ n ih => rw [solve,ih]; simp [DiscreteIQC.residual,plant,tap,shift,memory]
  right f := by
    funext n
    cases n <;> simp [DiscreteIQC.residual,plant,tap,shift,memory,solve]
  causal := by
    intro N f
    have h (n : ℕ) (hn : n < N) : solve t (cut N f) n = solve t f n := by
      induction n with
      | zero => simp [solve,cut,hn]
      | succ n ih => rw [solve,solve,ih (by omega)]; simp [cut,hn]
    funext n
    by_cases hn : n < N <;> simp [cut,hn,h]

def M : Mat 2 := !![1,-1;0,1]
def d : Fin 2 → ℕ := ![0,1]

theorem dhd : DHD M := by
  norm_num [DHD,M,Fin.sum_univ_two,Fin.forall_fin_two]

theorem symb (ω : Ω) : symbol d M ω = 2 - phase ω := by
  have he := Complex.mul_conj (phase ω)
  rw [Complex.normSq_eq_norm_sq,phase_norm] at he
  norm_num at he
  simp [symbol,d,M,Fin.sum_univ_two]
  linear_combination he

theorem fdi (ω : Ω) : 1/4 ≤ (conj (1 - H ω 1) * symbol d M ω).re := by
  rw [symb,map_sub,map_one,sub_mul,one_mul,Complex.sub_re]
  have h₁ := Complex.re_le_norm (phase ω)
  rw [phase_norm] at h₁
  have h₂ := Complex.re_le_norm (conj (H ω 1) * (2 - phase ω))
  have h₃ := norm_sub_le (2:ℂ) (phase ω)
  have he : ‖H ω 1‖ = 1/4 := by
    norm_num [H,B,norm_mul,phase_norm]
  rw [norm_mul,RCLike.norm_conj,he] at h₂
  norm_num [phase_norm] at h₃
  norm_num at h₂ ⊢
  linarith

theorem stable : ∃ K : ℝ, Nonempty (ClosedLoop plant (memory sat) K) :=
  ozf_scalar d dhd slope (tap_gain A 1) cg (by norm_num : (0:ℝ) < 1/4)
    rep (Filter.Eventually.of_forall fdi) (fun t _ _ => wp t)

#print axioms stable
end OZFAudit
