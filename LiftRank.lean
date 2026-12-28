import LiftGain
noncomputable section
namespace LiftCOP
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.OZF Finset Matrix
open DiscreteIQC.IO.Recovery
variable {d n : ℕ} {h : ℕ → ℝ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin (n+1))
abbrev Data (n d : ℕ) := Matrix (Idx n) (Fin d) ℝ
def ys (Z : Data n d) : Dim.Rect n d := Z.submatrix Sum.inl id
def xs (Z : Data n d) : Dim.Rect n d := Z.submatrix Sum.inr id
def gram (Z : Data n d) : Moment n := ∑ j, outer (fun i => Z i j)
def mat (W : Moment n) : Block n := of fun i j => W (i,j)
def xy (W : Moment n) : Dim.Sq n := of fun i j => W (Sum.inr i,Sum.inl j)
def gap (W : Moment n) (σ : Perm n) :=
  ∑ i, (Dim.border (xy W) i i - Dim.border (xy W) (σ i) i)
def Admiss (W : Moment n) := (mat W).PosSemidef ∧ ∀ σ, 0 ≤ gap W σ
def Cone (M : Block n) (d : ℕ) :=
  ∀ W, Admiss W → (mat W).rank ≤ d → 0 ≤ pairing M W

theorem matGram (Z : Data n d) : mat (gram Z) = Z * Zᵀ := by
  ext i j; simp [mat,gram,outer,Matrix.mul_apply]
theorem gram_psd (Z : Data n d) : (mat (gram Z)).PosSemidef := by
  rw [matGram]
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Z
theorem gram_rank (Z : Data n d) : (mat (gram Z)).rank ≤ d := by
  rw [matGram]
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width Z)

theorem gram_factor {W : Moment n} (hw : (mat W).PosSemidef) (hr : (mat W).rank ≤ d) :
    ∃ Z : Data n d, W = gram Z := by
  let e : Idx n ≃ Fin (n+n) := finSumFinEquiv
  obtain ⟨A,hA⟩ := Dim.factor (W:=reindex e e (mat W)) (hw.submatrix e.symm)
    ((rank_reindex e e _).le.trans hr)
  refine ⟨A.submatrix e id,?_⟩
  funext p
  rcases p with ⟨i,j⟩
  have a := congrArg (fun U : Dim.Sq (n+n) => U (e i) (e j)) hA
  simpa [reindex_apply,mat,gram,outer,Matrix.mul_apply] using a

theorem gapGram (Z : Data n d) :
    (∀ σ, 0 ≤ gap (gram Z) σ) ↔ Dim.Criteria (Dim.pad (xs Z)) (Dim.pad (ys Z)) := by
  have a : xy (gram Z) = xs Z * (ys Z)ᵀ := by
    ext i j
    simp [xy,gram,outer,xs,ys,Matrix.mul_apply]
  have e (σ : Perm n) : gap (gram Z) σ =
      -Dim.cost (fun i j => Dim.edge (Dim.pad (xs Z) i) (Dim.pad (ys Z) i)
        (Dim.pad (xs Z) j)) σ := by
    unfold gap Dim.cost
    rw [a,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Dim.pairing,← sum_sub_distrib,Dim.edge,← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    ring
  simp only [Dim.Criteria,e,neg_nonneg]

theorem interp (Z : Data n d) : (∀ σ, 0 ≤ gap (gram Z) σ) ↔
    ∃ f : MapD d, Dim.Allowed 1 f ∧ ∀ i, f (xs Z i + ys Z i) = ys Z i := by
  rw [gapGram]
  let s := fun i => Dim.pad (xs Z) i + Dim.pad (ys Z) i
  have e : (fun i => s i - (1:ℝ) • Dim.pad (ys Z) i) = Dim.pad (xs Z) := by
    funext i; simp [s]
  constructor
  · intro b
    rw [← e] at b
    obtain ⟨f,hf,hg⟩ := Dim.extend zero_lt_one 0 (show s 0 = 0 by simp [s])
      (Dim.pad_zero (ys Z)) b
    exact ⟨f,hf,fun i => by simpa [s] using hg i.succ⟩
  rintro ⟨f,hf,hg⟩
  have v : f ∘ s = Dim.pad (ys Z) := by
    funext i; cases i using Fin.cases <;> simp [s,hf.1,hg]
  have b := hf.2 _ s
  change Dim.Criteria (fun i => s i - (1:ℝ) • (f ∘ s) i) (f ∘ s) at b
  rw [v,e] at b
  exact b

def record (f : MapD d) (s : Fin n → Dim.V d) : Data n d :=
  of (Sum.elim (fun i => f (s i)) (fun i => s i - f (s i)))

theorem cone_iff (M : Block n) : Cone M d ↔ ValidD M d := by
  constructor
  · intro hc f hf s
    let Z := record f s
    have g : ∀ σ, 0 ≤ gap (gram Z) σ := (interp Z).mpr ⟨f,hf,fun i => by
      change f (s i - f (s i) + f (s i)) = f (s i)
      rw [sub_add_cancel]⟩
    have t := hc _ ⟨gram_psd Z,g⟩ (gram_rank Z)
    simp only [gram,map_sum,paired] at t
    exact t
  intro hv W hw hr
  obtain ⟨Z,rfl⟩ := gram_factor hw.1 hr
  obtain ⟨f,hf,e⟩ := (interp Z).mp hw.2
  have b := hv f hf (fun i => xs Z i + ys Z i)
  simp only [e,Pi.add_apply,add_sub_cancel_right] at b
  simp only [gram,map_sum,paired]
  exact b

theorem hierarchy {M : Block n} {r : ℕ} (le : d ≤ r) (a : ValidD M r) : ValidD M d :=
  (cone_iff M).mp fun w hw hr => (cone_iff M).mpr a w hw (hr.trans le)
theorem saturates (M : Block n) : ValidD M (2*n) ↔ ∀ d, ValidD M d := by
  refine ⟨fun a d => (cone_iff M).mp fun w hw _ => (cone_iff M).mpr a w hw ?_,fun h => h _⟩
  simpa [Idx,two_mul] using rank_le_card_width (mat w)

theorem rank_iff (D : Set ℕ) (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖) :
    Stable h D ↔ ∃ n : ℕ, 0 < n ∧ ∃ M : Block n, M.transpose = M ∧
      (∀ d ∈ D, Cone M d) ∧ Strict h M := by
  simp only [uniform_iff D h0 hh,TestD,cone_iff]
end LiftCOP
