import LiftRank
noncomputable section
namespace LiftCOP
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.OZF Finset Matrix
open DiscreteIQC.IO.Recovery
open scoped InnerProductSpace
variable {d n : ℕ} {h : ℕ → ℝ}
def atom (σ : Perm n) : Mat n := of fun i j =>
  (if i = j then 1 else 0) - (if σ j.succ = i.succ then 1 else 0)
def mix (a : Perm n → ℝ) : Mat n := ∑ σ, a σ • atom σ

theorem crossAtom (σ : Perm n) (y x : Vec n) :
    cross (atom σ) y x = ∑ i, anchor y i * (anchor x i - anchor x (σ i)) := by
  rw [Fin.sum_univ_succ]
  simp only [anchor_zero,zero_mul,zero_add,anchor_succ,cross]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  cases e : σ j.succ using Fin.cases with
  | zero => simp [atom,e,mul_ite,Ne.symm (Fin.succ_ne_zero _),mul_comm]
  | succ l => simp [atom,e,mul_sub,sum_sub_distrib,mul_ite,mul_comm]

theorem crossMix (a : Perm n → ℝ) (y x : Vec n) :
    cross (mix a) y x = ∑ σ, a σ * cross (atom σ) y x := by
  simp only [cross,mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm (f:=fun σ i => ∑ j, a σ * (x i * y j * atom σ i j))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun j _ => by ring

theorem mixDHD {a : Perm n → ℝ} (ha : ∀ σ, 0 ≤ a σ) : DHD (mix a) := by
  apply OZF.necessary
  intro y x h
  rw [crossMix]
  exact sum_nonneg fun σ _ => mul_nonneg (ha σ) (by rw [crossAtom]; exact Dim.rearrange h σ)

theorem gap_sum (Z : Data n d) (σ : Perm n) :
    gap (gram Z) σ = ∑ j, cross (atom σ) (fun i => ys Z i j) (fun i => xs Z i j) := by
  have a : xy (gram Z) = xs Z * (ys Z)ᵀ := by
    ext i j
    simp [xy,gram,outer,xs,ys,Matrix.mul_apply]
  have b (X : Dim.Rect n d) (i : Fin (n+1)) (j : Fin d) :
      anchor (fun t => X t j) i = Dim.pad X i j := by
    cases i using Fin.cases <;> simp
  simp only [gap,a,Dim.pairing,← sum_sub_distrib,crossAtom,b]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem pairMix {W : Moment n} (ps : (mat W).PosSemidef) (a : Perm n → ℝ) :
    pairing (ozfBlock (mix a)) W = ∑ σ, a σ * gap W σ := by
  obtain ⟨Z,rfl⟩ := gram_factor ps (rank_le_card_width _)
  simp only [gap_sum,mul_sum]
  simp only [gram,map_sum,paired,full_ozf,crossMix]
  rw [sum_comm]
  rfl

theorem mixValid {a : Perm n → ℝ} (ha : ∀ σ, 0 ≤ a σ) (d : ℕ) :
    ValidD (ozfBlock (mix a)) d := by
  apply (cone_iff _).mp
  intro W hw _
  rw [pairMix hw.1]
  exact sum_nonneg fun σ _ => mul_nonneg (ha σ) (hw.2 σ)

theorem specPSD (ω : Ω) : (mat (spec h n ω)).PosSemidef := by
  let Z : Data n 2 := of fun i => ![(wave h n ω i).re,(wave h n ω i).im]
  have e : spec h n ω = gram Z := by
    funext p
    simp [spec,gram,Fin.sum_univ_two,outer,Z,Complex.inner]
    ring
  rw [e];exact gram_psd Z

def feature (n : ℕ) (W : Moment n) : Perm n → ℝ :=
  fun σ => pairing (ozfBlock (atom σ)) W
theorem feat_eq {W : Moment n} (ps : (mat W).PosSemidef) :
    feature n W = gap W := by
  obtain ⟨Z,rfl⟩ := gram_factor ps (rank_le_card_width _)
  funext σ
  rw [gap_sum]
  simp only [feature,gram,map_sum,paired,full_ozf]
  rfl

theorem contFeat (hh : Summable fun i => ‖h i‖) :
    Continuous (fun ω => feature n (spec h n ω)) := by
  have hp : Continuous phase := (fourier (-1) : C(Ω,ℂ)).continuous
  have cw (i : Idx n) : Continuous (fun ω => wave h n ω i) := by
    cases i with
    | inl k => exact (hp.pow _).mul continuous_const
    | inr k =>
      simp only [Recovery.wave,freqWindow,Sum.elim_inr,H,smul_apply,
        ContinuousLinearMap.id_apply,smul_eq_mul,mul_one]
      exact (hp.pow _).mul ((response_cont hh).sub continuous_const)
  have cs : Continuous (spec h n) := continuous_pi fun p => (cw p.1).inner (𝕜:=ℝ) (cw p.2)
  exact continuous_pi fun σ => (pairing (ozfBlock (atom σ))).continuous_of_finiteDimensional.comp cs
end LiftCOP
