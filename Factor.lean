import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Theorem6Explicit
noncomputable section
namespace Dim
open Matrix Finset
variable {p d : ℕ}
abbrev Rect (p d : ℕ) := Matrix (Fin p) (Fin d) ℝ
abbrev Sq (p : ℕ) := Rect p p

theorem diag_factor {v : Fin p → ℝ} (hv : ∀ i, 0 ≤ v i)
    (h : (diagonal v).rank ≤ d) : ∃ B : Rect p d, diagonal v = B * Bᵀ := by
  classical
  rw [rank_diagonal] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card {i // v i ≠ 0} ≤ Fintype.card (Fin d) by simpa using h)
  let b (i : Fin p) (j : Fin d) :=
    if h : v i ≠ 0 then (if e ⟨i,h⟩ = j then Real.sqrt (v i) else 0) else 0
  refine ⟨Matrix.of b,?_⟩
  ext i j
  rw [Matrix.mul_apply,diagonal_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hi : v i ≠ 0
  · by_cases hj : v j ≠ 0
    · by_cases hij : i = j
      · subst j
        simp [b,hi,ite_mul,Real.mul_self_sqrt (hv i)]
      simp [b,hi,hj,hij,ite_mul]
    have ne : i ≠ j := by intro h;subst j; contradiction
    simp [b,hi,ne]
  push Not at hi; simp [b,hi]

/-- A real PSD matrix of rank at most d has a factor with exactly d columns. -/
theorem factor {W : Sq p} (hw : W.PosSemidef) (hr : W.rank ≤ d) :
    ∃ Y : Rect p d, W = Y * Yᵀ := by
  let U : Sq p := hw.1.eigenvectorUnitary
  let v := hw.1.eigenvalues
  have uu : Uᵀ * U = 1 := by
    have e := Matrix.UnitaryGroup.star_mul_self hw.1.eigenvectorUnitary
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using e
  have spec : W = U * diagonal v * Uᵀ := by
    simpa [U,v,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,Function.comp_def] using
      hw.1.spectral_theorem
  have back : Uᵀ * W * U = diagonal v := by
    conv_lhs => rw [spec]
    simp only [← Matrix.mul_assoc,uu,one_mul]
    rw [Matrix.mul_assoc,uu,mul_one]
  have low : (diagonal v).rank ≤ d := by
    rw [← back]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr)
  obtain ⟨B,b⟩ := diag_factor hw.eigenvalues_nonneg low
  refine ⟨U * B,?_⟩
  exact spec.trans (by rw [show diagonal v = B * Bᵀ from b,transpose_mul];simp only [Matrix.mul_assoc])
end Dim
