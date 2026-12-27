import Interpolation
import Factor
noncomputable section
namespace Dim
open Matrix Finset
variable {p d : ℕ} {a : ℝ} {C W : Sq p}

def pad (Y : Rect p d) : Fin (p+1) → V d := Fin.cons 0 (fun i => Y i)
@[simp] theorem pad_zero (Y : Rect p d) : pad Y 0 = 0 := Fin.cons_zero _ _
@[simp] theorem pad_succ (Y : Rect p d) (i : Fin p) : pad Y i.succ = Y i :=
  Fin.cons_succ _ _ _

def border (A : Sq p) (i j : Fin (p+1)) : ℝ := Fin.cases 0
  (fun u => Fin.cases 0 (fun v => A u v) j) i

/-- Expansion of tr(Eᵀ(I-P)ELW). The anchor is first. -/
def B (L W : Sq p) (σ : Equiv.Perm (Fin (p+1))) :=
  ∑ i, (border (L*W) i i - border (L*W) (σ i) i)

def Feasible (L W : Sq p) :=
  W.PosSemidef ∧ W.trace = 1 ∧ ∀ σ, 0 ≤ B L W σ

def Test (L : Sq p) (d : ℕ) := ∃ W, Feasible L W ∧ W.rank ≤ d

/-- C acts independently on columns. A single map acts on every row. -/
def Realises (C : Sq p) (a : ℝ) (d : ℕ) :=
  ∃ (f : V d → V d) (Y : Rect p d), Allowed a f ∧ Y ≠ 0 ∧ ∀ i, f ((C*Y) i) = Y i

def L (C : Sq p) (a : ℝ) := C - a • (1 : Sq p)

theorem pairing (A Y : Rect p d) (i j : Fin (p+1)) :
    border (A*Yᵀ) i j = ∑ k, pad A i k * pad Y j k := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border,Matrix.mul_apply]

theorem B_eq (T : Sq p) (Y : Rect p d) (σ : Equiv.Perm (Fin (p+1))) :
    B T (Y*Yᵀ) σ = -cost (fun i j => edge (pad (T*Y) i) (pad Y i) (pad (T*Y) j)) σ := by
  unfold B cost
  rw [← Matrix.mul_assoc,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [pairing,← sum_sub_distrib,edge,← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem perm_iff (T : Sq p) (Y : Rect p d) :
    (∀ σ, 0 ≤ B T (Y*Yᵀ) σ) ↔ Criteria (pad (T*Y)) (pad Y) := by
  simp only [Criteria,B_eq,neg_nonneg]

theorem pad_L (C : Sq p) (a : ℝ) (Y : Rect p d) :
    pad (L C a * Y) = fun i => pad (C*Y) i - a • pad Y i := by
  funext i
  cases i using Fin.cases
  · simp
  rw [pad_succ,pad_succ,pad_succ,L,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
  rfl

theorem energy_iff (Y : Rect p d) : 0 < (Y*Yᵀ).trace ↔ Y ≠ 0 := by
  constructor
  · rintro e rfl; simp at e
  intro h
  obtain ⟨i,j,b⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! e
    exact h (Matrix.ext e)
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply]
  exact sum_pos' (fun i _ => sum_nonneg fun j _ => mul_self_nonneg _)
    ⟨i,mem_univ _,sum_pos' (fun j _ => mul_self_nonneg _) ⟨j,mem_univ _,by nlinarith [sq_pos_of_ne_zero b]⟩⟩

theorem normalize (T : Sq p) (Y : Rect p d) (n : Y ≠ 0)
    (h : Criteria (pad (T*Y)) (pad Y)) : Test T d := by
  let r := (Y*Yᵀ).trace⁻¹
  have hr : 0 < r := inv_pos.mpr ((energy_iff _).mpr n)
  have ps : (Y*Yᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Y
  refine ⟨r • (Y*Yᵀ),⟨ps.smul hr.le,?_,?_⟩,?_⟩
  · rw [trace_smul,smul_eq_mul];exact inv_mul_cancel₀ ((energy_iff _).mpr n).ne'
  · intro σ
    have eq (A : Sq p) (i j) : border (r • A) i j = r*border A i j := by
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [border]
    simpa only [B,Matrix.mul_smul,eq,mul_sum,mul_sub] using
      mul_nonneg hr.le ((perm_iff T Y).mpr h σ)
  rw [← Matrix.smul_mul]
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (r • Y))

theorem proposition7 (ha : 0 < a) : Realises C a d ↔ Test (L C a) d := by
  constructor
  · rintro ⟨f,Y,⟨z,b⟩,n,e⟩
    have t : f ∘ pad (C*Y) = pad Y := by
      funext i; cases i using Fin.cases <;> simp [z,e]
    apply normalize _ Y n
    have h := b (p+1) (pad (C*Y))
    rw [t] at h
    rw [pad_L]
    simpa only [← Function.comp_apply (f:=f) (g:=pad (C*Y)),t] using h
  rintro ⟨W,⟨ps,tr,h⟩,r⟩
  obtain ⟨Y,rfl⟩ := factor ps r
  have c := (perm_iff _ _).mp h
  rw [pad_L] at c
  obtain ⟨f,hf,m⟩ := extend ha 0 (pad_zero (C*Y)) (pad_zero Y) c
  exact ⟨f,Y,hf,(energy_iff _).mp (by rw [tr];exact one_pos),
    fun i => by simpa using m i.succ⟩

theorem minimum_dimension (ha : 0 < a) (h : ∃ W, Feasible (L C a) W) :
    ∃ W, Feasible (L C a) W ∧ (∀ U, Feasible (L C a) U → W.rank ≤ U.rank) ∧
      ∀ d, Realises C a d ↔ W.rank ≤ d := by
  classical
  have ex : ∃ n : ℕ, ∃ W, Feasible (L C a) W ∧ W.rank = n :=
    h.elim fun W hw => ⟨_,W,hw,rfl⟩
  obtain ⟨W,hW,r⟩ := Nat.find_spec ex
  have least (U) (u : Feasible (L C a) U) : W.rank ≤ U.rank :=
    r.trans_le (Nat.find_min' ex ⟨U,u,rfl⟩)
  refine ⟨W,hW,least,fun d => ?_⟩
  rw [proposition7 ha]
  exact ⟨fun ⟨U,u,b⟩ => (least U u).trans b,fun b => ⟨W,hW,b⟩⟩
end Dim
