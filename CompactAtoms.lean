import InputOutput.DiscreteTime.COPSeparation
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.Ring

/-! Theorem 3. Restrict the spectral atoms before separation, and
apply Carathéodory in the space of symmetric moments. -/
noncomputable section
namespace DiscreteIQC.IO.Recovery.Compact
open OZF Finset Filter
open scoped InnerProductSpace
variable {N : ℕ} {h : Sig} {S : Set Ω}

def budget (N : ℕ) := N * (2*N+1) + 1

def project (N : ℕ) : Moment N →ₗ[ℝ] (Sym2 (Idx N) → ℝ) where
  toFun z p := z p.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension (N : ℕ) :
    Module.finrank ℝ (Sym2 (Idx N) → ℝ) + 1 = budget N := by
  have hs : Fintype.card (Sym2 (Idx N)) = (Fintype.card (Idx N) + 1).choose 2 :=
    Finset.card_sym2 _
  rw [Module.finrank_pi,hs,Nat.choose_two_right]
  simp only [Idx,Fintype.card_sum,Fintype.card_fin,Nat.add_sub_cancel,budget]
  rw [show (N+N+1)*(N+N) = N*(2*N+1)*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]

def family (h : Sig) (N : ℕ) (S : Set Ω) : Set (Moment N) :=
  outer '' (Metric.sphere 0 1 ∩ {z | graphOK z}) ∪ (fun ω => -spec h N ω) '' S

theorem symmetric {z : Moment N} (hz : z ∈ family h N S) (i j : Idx N) :
    z (i,j) = z (j,i) := by
  rcases hz with ⟨v,_,rfl⟩ | ⟨ω,_,rfl⟩
  · exact mul_comm _ _
  exact congrArg (fun x : ℝ => -x) (real_inner_comm (wave h N ω j) (wave h N ω i))

theorem short_mix (hz : (0 : Moment N) ∈ convexHull ℝ (family h N S)) :
    ∃ n ≤ budget N, ∃ (w : Fin n → ℝ) (z : Fin n → Moment N),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ family h N S) ∧
      ∑ i, w i • z i = 0 := by
  have hp : 0 ∈ convexHull ℝ (project N '' family h N S) := by
    rw [← LinearMap.image_convexHull]
    exact ⟨0,hz,map_zero _⟩
  obtain ⟨n,hn,w,y,hw,hs,hy,he⟩ := finite_mix hp
  rw [dimension] at hn
  choose z hz' eq using hy
  refine ⟨n,hn,w,z,hw,hs,hz',?_⟩
  funext p
  obtain ⟨i,j⟩ := p
  have k := congrFun he (Sym2.mk i j)
  rw [Finset.sum_apply] at k ⊢
  refine Eq.trans (sum_congr rfl fun l _ => ?_) k
  rw [← eq l,Pi.smul_apply,Pi.smul_apply]
  apply congrArg (fun r : ℝ => w l • r)
  change z l (i,j) = z l (Sym2.mk i j).out
  have e := Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j))
  change z l (i,j) = z l ((Sym2.mk i j).out.1,(Sym2.mk i j).out.2)
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b];exact symmetric (hz' l) _ _

theorem compact_family (hc : IsCompact S) (hh : Summable fun i => ‖h i‖) (N : ℕ) : IsCompact (family h N S) := by
  have gc : IsClosed {z : Column N | graphOK z} := by
    simp only [graphOK,K,Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    have ca (f : Fin N → Idx N) (k : Fin (N+1)) :
        Continuous (fun z : Column N => anchor (z ∘ f) k) := by
      cases k using Fin.cases with
      | zero => simp; exact continuous_const
      | succ l => simp only [anchor_succ,Function.comp_apply]; exact continuous_apply _
    exact isClosed_le continuous_const (((ca _ _).sub (ca _ _)).mul ((ca _ _).sub (ca _ _)))
  apply IsCompact.union
  · apply ((isCompact_sphere _ _).inter_right gc).image
    unfold outer
    fun_prop
  have hp : Continuous phase := (fourier (-1) : C(Ω,ℂ)).continuous
  have cw (i : Idx N) : Continuous (fun ω => wave h N ω i) := by
    cases i with
    | inl k => exact (hp.pow _).mul continuous_const
    | inr k =>
      simp only [wave,freqWindow,Sum.elim_inr,H,smul_apply,
        ContinuousLinearMap.id_apply,smul_eq_mul,mul_one]
      exact (hp.pow _).mul ((response_cont hh).sub continuous_const)
  apply hc.image
  apply Continuous.neg
  apply continuous_pi
  intro p
  exact (cw p.1).inner (𝕜:=ℝ) (cw p.2)

def Primal (h : Sig) (N : ℕ) (S : Set Ω) := ∃ M : Block N, M.transpose = M ∧ Certificate M ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ ω ∈ S, density M (wave h N ω) ≤ -ε

theorem separate_on (hc : IsCompact S) (hh : Summable fun i => ‖h i‖)
    (hz : (0 : Moment N) ∉ convexHull ℝ (family h N S)) : Primal h N S := by
  obtain ⟨f,u,hf,hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (compact_hull (compact_family hc hh N)).isClosed hz
  rw [map_zero] at hf
  obtain ⟨M,hm,hr⟩ := represent f
  refine ⟨M,hm,(full_iff M).mp ?_,u,hf,?_⟩
  · intro y x hk
    let z : Column N := Sum.elim y x
    have g : graphOK z := hk
    change 0 ≤ full M (z ∘ Sum.inl) (z ∘ Sum.inr)
    rw [← paired]
    by_cases e : z = 0
    · rw [e,show outer (0 : Column N) = 0 by ext; simp [outer],map_zero]
    let c := ‖z‖⁻¹
    have hs : c • z ∈ Metric.sphere (0 : Column N) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
        (show 0 < c by unfold c; positivity)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)
    have l := hsep (outer (c • z)) (subset_convexHull ℝ _
      (Or.inl ⟨_,⟨hs,graph_scale g c⟩,rfl⟩))
    rw [← hr _ (fun i j => mul_comm _ _),outer_scale,map_smul,smul_eq_mul] at l
    exact (pos_of_mul_pos_right (hf.trans l) (sq_nonneg _)).le
  intro ω hω
  have l := hsep (-spec h N ω) (subset_convexHull ℝ _ (Or.inr ⟨ω,hω,rfl⟩))
  rw [map_neg,← hr _ (fun i j => real_inner_comm _ _),paired_spec] at l
  linarith

end DiscreteIQC.IO.Recovery.Compact
