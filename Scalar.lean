import RankTest
noncomputable section
namespace Dim
open Matrix Finset DiscreteIQC DiscreteIQC.OZF DiscreteIQC.IO
variable {p : ℕ}

theorem swap_B (T W : Sq p) (i j : Fin (p+1)) :
    B T W (Equiv.swap i j) = border (T*W) i i - border (T*W) j i +
      (border (T*W) j j - border (T*W) i j) := by
  by_cases e : i=j
  · subst j;simp [B]
  let A := border (T*W)
  have step (u : Fin (p+1)) : A u u - A (Equiv.swap i j u) u =
      (if u=i then A i i - A j i else 0) + (if u=j then A j j - A i j else 0) := by
    by_cases f : u=i
    · subst u;simp [e]
    by_cases g : u=j
    · subst u;simp [f]
    simp [Equiv.swap_apply_of_ne_of_ne f g,f,g]
  unfold B
  change (∑ u, (A u u - A (Equiv.swap i j u) u)) = _
  simp only [step,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,A]

theorem diagonal_nonneg {T W : Sq p} (h : Feasible T W) (i : Fin p) :
    0 ≤ (T*W) i i := by
  have b := h.2.2 (Equiv.swap i.succ 0)
  rw [swap_B] at b
  simpa [border] using b

theorem rearrange {x y : V p} (h : K y x) (σ : Equiv.Perm (Fin (p+1))) :
    0 ≤ ∑ i, anchor y i * (anchor x i - anchor x (σ i)) := by
  let M : Mat (p+1) := Matrix.of fun i j =>
    (if i=j then (1:ℝ) else 0) - (if σ i=j then 1 else 0)
  have m : DHD M := by
    refine ⟨?_,?_,?_⟩
    · intro i j ne
      simp only [M,of_apply,ite_eq_right ne]
      split <;> norm_num
    · intro i
      simp [M,sum_sub_distrib]
    intro j
    simp [M,sum_sub_distrib,← σ.eq_symm_apply]
  have g : K (anchor x) (anchor y) := by
    let f : Fin (p+2) → Fin (p+1) := Fin.cases 0 id
    have a (v : V p) (i) : anchor (anchor v) i = anchor v (f i) := by
      cases i using Fin.cases <;> simp [f]
    intro i j
    rw [a,a,a,a]
    exact h.swap _ _
  have b := sufficient m _ _ g
  simpa [OZF.cross,M,mul_sub,sum_sub_distrib,mul_ite] using b

theorem rank_one (T : Sq p) :
    Test T 1 ↔ ∃ y : V p, y ≠ 0 ∧ K y (T *ᵥ y) := by
  constructor
  · rintro ⟨W,⟨pos,tr,h⟩,r⟩
    obtain ⟨Y,rfl⟩ := factor pos r
    let y := fun i => Y i 0
    have b (i j : Fin (p+1)) : border (T*(Y*Yᵀ)) i j = anchor (T *ᵥ y) i * anchor y j := by
      rw [← Matrix.mul_assoc,pairing]
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [y,Matrix.mul_apply,mulVec,dotProduct]
    refine ⟨y,?_,?_⟩
    · intro z
      have ey : Y = 0 := by
        ext i j
        have e : j = 0 := Subsingleton.elim _ _
        rw [e]; exact congrFun z i
      simp [ey] at tr
    intro i j
    have t := h (Equiv.swap i j)
    rw [swap_B,b,b,b,b] at t
    linarith
  rintro ⟨y,n,g⟩
  let Y : Rect p 1 := Matrix.of fun i _ => y i
  have hn : Y ≠ 0 := by
    intro z; apply n;funext i;exact congrArg (fun A : Rect p 1 => A i 0) z
  apply normalize T Y hn
  apply (perm_iff T Y).mp
  intro σ
  have b (i j : Fin (p+1)) : border (T*(Y*Yᵀ)) i j = anchor (T *ᵥ y) i * anchor y j := by
    rw [← Matrix.mul_assoc,pairing]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Y,Matrix.mul_apply,mulVec,dotProduct]
  simp only [B,b]
  simpa only [mul_sub,mul_comm] using rearrange g σ

variable {h : ℕ → ℝ} [NeZero p]
def plant (h : ℕ → ℝ) (hh : Summable fun j => ‖h j‖) (p : ℕ) [NeZero p] : Sq p :=
  LinearMap.toMatrix' (Periodic.circ h hh p)
theorem action (hh : Summable fun j => ‖h j‖) (a : ℝ) (y : V p) :
    L (plant h hh p) a *ᵥ y = Periodic.circ h hh p y - a • y := by
  rw [L,plant,sub_mulVec,LinearMap.toMatrix'_mulVec,smul_mulVec,one_mulVec]

theorem scalar_grid (hh : Summable fun j => ‖h j‖) {k : ℝ} (hk : 0 < k) :
    Test (L (plant h hh p) k⁻¹) 1 ↔ Grid.Supported (k • h) p p := by
  rw [rank_one,(Grid.theorem6_full hh hk).1]
  simp only [action,Grid.Graph]
end Dim
