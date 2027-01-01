import EffectivePhase
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Scalar phase test for full COP multipliers.
The delay order is y followed by x, with lag j represented by exp(-ι ω j).
The manuscript’s four-sample numerical example is separate. -/

noncomputable section
namespace DiscreteIQC.Phase51
open Real Finset OZF Phase52
open scoped ComplexConjugate
set_option maxHeartbeats 1200000
variable {N : ℕ} {A B C : Mat N}

/-- Quadratic forms on the two coordinate axes. -/
theorem diagonal_nonneg (cert : Certificate (Matrix.fromBlocks A B B.transpose C))
    (u : Vec N) : 0 ≤ dotProduct u (A.mulVec u) ∧ 0 ≤ dotProduct u (C.mulVec u) := by
  have az (i : Fin (N+1)) : anchor (0 : Vec N) i = 0 := by
    cases i using Fin.cases <;> simp
  have h := (full_iff _).mpr cert
  have a := h u 0 (by intro i j; simp [az])
  have c := h 0 u (by intro i j; simp [az])
  constructor
  · simpa [block_value,cross_eq] using a
  · simpa [block_value,cross_eq] using c

theorem diagonal_psd (cert : Certificate (Matrix.fromBlocks A B B.transpose C))
    (ha : A.transpose = A) (hc : C.transpose = C) :
    A.PosSemidef ∧ C.PosSemidef := by
  constructor
  · apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    exact ⟨by simpa [Matrix.IsHermitian] using ha,
      fun u => by simpa using (diagonal_nonneg cert u).1⟩
  · apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    exact ⟨by simpa [Matrix.IsHermitian] using hc,
      fun u => by simpa using (diagonal_nonneg cert u).2⟩

lemma cross_symbol (M : Mat N) (ω : ℝ) (f g : ℂ) :
    cross M (fun i => (Phase52.tap ω i * g).re) (fun i => (Phase52.tap ω i * f).re)
      + cross M (fun i => (Phase52.tap ω i * g).im) (fun i => (Phase52.tap ω i * f).im)
    = (Phase52.symbol M ω * (conj f * g)).re := by
  simp only [cross,Phase52.symbol,sum_mul,Complex.re_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [Complex.mul_re,Complex.mul_im]
  ring

def plantVector (N : ℕ) (ω : ℝ) (F : ℂ) : Idx N → ℂ :=
  Sum.elim (fun i => Phase52.tap ω i) (fun i => Phase52.tap ω i * (-F))

theorem expansion (A B C : Mat N) (ω : ℝ) (F : ℂ) :
    density (Matrix.fromBlocks A B B.transpose C) (plantVector N ω F) =
      Phase52.Q (Phase52.symbol A ω).re (Phase52.symbol B ω) (Phase52.symbol C ω).re F := by
  rw [density_split]
  have split (f : ℂ → ℝ) : (fun i => f (plantVector N ω F i)) =
      Sum.elim (fun i => f (Phase52.tap ω i * 1)) (fun i => f (Phase52.tap ω i * (-F))) := by
    funext i
    cases i <;> simp [plantVector]
  rw [split Complex.re,split Complex.im]
  change full _ _ _ + full _ _ _ = _
  rw [block_value,block_value]
  have a := cross_symbol A ω 1 1
  have b := cross_symbol B ω 1 (-F)
  have c := cross_symbol C ω (-F) (-F)
  rw [map_one,one_mul,mul_one] at a
  rw [map_one,one_mul,mul_neg,Complex.neg_re] at b
  rw [mul_comm (conj (-F)),Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_neg,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at c
  unfold Phase52.Q
  linarith only [a,b,c]

/-- Column index minus row index is the delay, including negative delays. -/
def lagCoeff (M : Mat N) (l : ℤ) : ℝ :=
  ∑ i, ∑ j, if (j.val : ℤ) - i.val = l then M i j else 0

lemma tap_pair (ω : ℝ) (i j : Fin N) :
    conj (Phase52.tap ω i) * Phase52.tap ω j = (cis ω)^(-((j.val:ℤ)-i.val)) := by
  have a : conj (Phase52.tap ω i) = (cis ω)^(i.val:ℤ) := by
    rw [zpow_natCast,cis_pow]
    simp [Phase52.tap,cis,← Complex.exp_conj]
    ring_nf
  have hn : cis ω ≠ 0 := Complex.exp_ne_zero _
  rw [a,tap_z,← zpow_add₀ hn]
  congr 1
  omega

/-- A real Laurent expansion supported on the lags 1-N through N-1. -/
theorem laurent (M : Mat N) (ω : ℝ) :
    Phase52.symbol M ω = ∑ l ∈ Icc (1-(N:ℤ)) ((N:ℤ)-1),
      (lagCoeff M l : ℂ) * (cis ω)^(-l) := by
  unfold lagCoeff Phase52.symbol
  simp only [Complex.ofReal_sum,sum_mul]
  rw [sum_comm (s := Icc _ _)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := Icc _ _)]
  apply sum_congr rfl
  intro j _
  have hb : (j.val : ℤ) - i.val ∈ Icc (1-(N:ℤ)) ((N:ℤ)-1) := by
    rw [mem_Icc]
    omega
  rw [tap_pair]
  simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,
    sum_ite_eq,ite_eq_left hb]
  ring

theorem phase_test (A B C : Mat N) (ω ε : ℝ) (F : ℂ) :
    density (Matrix.fromBlocks A B B.transpose C) (plantVector N ω F) ≤ -ε ↔
      (Phase52.symbol A ω).re + (Phase52.symbol C ω).re * ‖F‖^2 + ε ≤
        2 * (Phase52.symbol B ω * F).re := by
  rw [expansion,Phase52.Q]
  constructor <;> intro h <;> linarith

theorem proposition_5_1 (cert : Certificate (Matrix.fromBlocks A B B.transpose C))
    (ha : A.transpose = A) (hc : C.transpose = C) (F : ℝ → ℂ) {ε : ℝ} (he : 0 < ε)
    (hfd : ∀ ω, density (Matrix.fromBlocks A B B.transpose C) (plantVector N ω (F ω)) ≤ -ε) :
    A.PosSemidef ∧ C.PosSemidef ∧
    ∀ ω, (Phase52.symbol B ω =
      ∑ l ∈ Icc (1-(N:ℤ)) ((N:ℤ)-1), (lagCoeff B l : ℂ) * (cis ω)^(-l)) ∧
      0 < ε / 2 ∧ ε / 2 ≤ (Phase52.symbol B ω * F ω).re := by
  obtain ⟨a,c⟩ := diagonal_psd cert ha hc
  refine ⟨a,c,fun ω => ⟨laurent B ω, by positivity, ?_⟩⟩
  have hd : (3:ℝ) * (π/3) = π := by ring
  have hu : 2*(π/3) < π := by linarith [pi_pos]
  obtain ⟨hA,hC⟩ := Phase52.axes (p:=3) (d:=π/3) (by norm_num; exact hd) (by positivity) hu cert ω
  have hf := (phase_test A B C ω ε (F ω)).mp (hfd ω)
  linarith [mul_nonneg hC (sq_nonneg ‖F ω‖)]

end DiscreteIQC.Phase51
