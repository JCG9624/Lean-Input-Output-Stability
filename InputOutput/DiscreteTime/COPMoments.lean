module
public import InputOutput.DiscreteTime.COPHull
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology InnerProductSpace
variable {N : ℕ} {h : Sig}

abbrev Column (N : ℕ) := Idx N → ℝ
abbrev Moment (N : ℕ) := Idx N × Idx N → ℝ
def graphOK (z : Column N) := K (z ∘ Sum.inl) (z ∘ Sum.inr)
def outer (z : Column N) : Moment N := fun p => z p.1 * z p.2
def wave (h : Sig) (N : ℕ) (ω : Ω) := freqWindow (delays N) ω (H h ω 1) 1
def spec (h : Sig) (N : ℕ) (ω : Ω) : Moment N :=
  fun p => ⟪wave h N ω p.1,wave h N ω p.2⟫_ℝ

def atoms (h : Sig) (N : ℕ) : Set (Moment N) :=
  outer '' (Metric.sphere 0 1 ∩ {z | graphOK z}) ∪ Set.range (fun ω => -spec h N ω)

theorem graph_scale {z : Column N} (hz : graphOK z) (c : ℝ) : graphOK (c • z) := by
  have eq (f : Fin N → Idx N) (i : Fin (N+1)) :
      anchor ((c • z) ∘ f) i = c * anchor (z ∘ f) i := by
    cases i using Fin.cases <;> simp
  intro i j
  rw [eq,eq,eq,eq,← mul_sub,← mul_sub,mul_mul_mul_comm]
  exact mul_nonneg (mul_self_nonneg _) (hz i j)

theorem outer_scale (z : Column N) (c : ℝ) : outer (c • z) = c^2 • outer z := by
  funext p
  simp only [outer,Pi.smul_apply,smul_eq_mul]; ring

theorem response_cont (hh : Summable fun i => ‖h i‖) : Continuous (response h) := by
  have hp : Continuous phase := (fourier (-1) : C(Ω,ℂ)).continuous
  unfold response
  apply continuous_tsum _ hh
  · intro i ω; simp [phase_norm]
  intro i
  exact continuous_const.mul (hp.pow _)

theorem compact_atoms (hh : Summable fun i => ‖h i‖) (N : ℕ) : IsCompact (atoms h N) := by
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
  apply isCompact_range
  apply Continuous.neg
  apply continuous_pi
  intro p
  exact (cw p.1).inner (𝕜:=ℝ) (cw p.2)

def pairing (M : Block N) : Moment N →ₗ[ℝ] ℝ where
  toFun z := ∑ i, ∑ j, M i j * z (i,j)
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by intro c z; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum, mul_left_comm c]

theorem paired (M : Block N) (z : Column N) : pairing M (outer z) =
    full M (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  have e : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext i; cases i <;> rfl
  rw [full,e,quad_sum]
  simp [pairing,outer,mul_comm]

theorem paired_spec (M : Block N) (ω : Ω) : pairing M (spec h N ω) =
    density M (wave h N ω) := rfl

end DiscreteIQC.IO.Recovery
