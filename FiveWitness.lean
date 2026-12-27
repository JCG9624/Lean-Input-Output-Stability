import Proposition7
import Mathlib.Tactic.FinCases
noncomputable section
namespace Dim.Five
open Matrix Finset
set_option maxHeartbeats 4000000

def C : Sq 5 := !![165402/153217,-151281/153217,118782/153217,-69474/153217,6968/153217; 6968/153217,165402/153217,-151281/153217,118782/153217,-69474/153217; -69474/153217,6968/153217,165402/153217,-151281/153217,118782/153217; 118782/153217,-69474/153217,6968/153217,165402/153217,-151281/153217; -151281/153217,118782/153217,-69474/153217,6968/153217,165402/153217]
def T : Sq 5 := L C (10/21)
def prev : Fin 5 → Fin 5 := ![4,0,1,2,3]

/-- Rowwise verification of (10 I + 18 S + 9 S²) C = 11 S + 6 S². -/
theorem recurrence (i j : Fin 5) :
    10*C i j + 18*C (prev i) j + 9*C (prev (prev i)) j =
    (if prev i = j then 11 else 0) + (if prev (prev i) = j then 6 else 0) := by
  fin_cases i <;> fin_cases j <;> norm_num [prev,C]

/-- Rows follow chronological order. The anchor will be label 0, not time 0. -/
def Y : Rect 5 2 := !![-13,-58; 1,0; -21,100; 83,92; -1,7]
def X : Rect 5 2 := !![-202035809/3217557,3648952/3217557; 275249909/3217557,-5090618/153217; -13706247/153217,3932594/3217557; 127343149/3217557,26315041/3217557; 84636121/3217557,9345134/459651]

theorem product : T*Y = X := by
  rw [T,L,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_five,C,X,Y]

theorem nonzero : Y ≠ 0 := by
  intro z
  have e := congrArg (fun A : Rect 5 2 => A 0 0) z
  norm_num [Y] at e

theorem fundamental (j : Fin 5) (ne : j ≠ 0) : Y j ≠ Y 0 := by
  intro eq
  have e := congrFun eq 0
  fin_cases j <;> (first | exact ne rfl | norm_num [Y] at e)

/-- A strict assignment potential. Every moved label costs at least 171196/86961. -/
def b : Fin 6 → ℝ := ![0,3,70,347,26,45]
def gain (i j : Fin 6) := edge (pad X i) (pad Y i) (pad X j)
def slack (i j : Fin 6) := b j - b i - gain i j

def AX : Rect 6 2 := !![0,0; -202035809/3217557,3648952/3217557; 275249909/3217557,-5090618/153217; -13706247/153217,3932594/3217557; 127343149/3217557,26315041/3217557; 84636121/3217557,9345134/459651]
def AY : Rect 6 2 := !![0,0; -13,-58; 1,0; -21,100; 83,92; -1,7]
theorem ax (i : Fin 6) : pad X i = AX i := by funext a; fin_cases i <;> fin_cases a <;> rfl
theorem ay (i : Fin 6) : pad Y i = AY i := by funext a; fin_cases i <;> fin_cases a <;> rfl

theorem local_bound (i j : Fin 6) : (if i=j then (0:ℝ) else 171196/86961) ≤ slack i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [slack,b,gain,edge,Fin.sum_univ_two,ax,ay,AX,AY]

theorem margin_eq (σ : Equiv.Perm (Fin 6)) :
    B T (Y * Yᵀ) σ = ∑ i, slack i (σ i) := by
  rw [B_eq,product]
  simp only [slack,sum_sub_distrib,Equiv.sum_comp σ b,sub_self,zero_sub,gain,cost]

theorem slack_nn (i j : Fin 6) : 0 ≤ slack i j :=
  le_trans (by split <;> norm_num) (local_bound i j)

theorem all_perms (σ : Equiv.Perm (Fin 6)) : 0 ≤ B T (Y*Yᵀ) σ := by
  rw [margin_eq];exact sum_nonneg fun _ _ => slack_nn _ _

theorem attained : slack 2 4 = 171196/86961 := by
  norm_num [slack,b,gain,edge,Fin.sum_univ_two,ax,ay,AX,AY]

theorem energy : (Y*Yᵀ).trace = 29378 := by
  norm_num [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_five,Fin.sum_univ_two,Y]

theorem two : Test T 2 :=
  normalize T Y nonzero ((perm_iff T Y).mp all_perms)

/-- A total two-channel map realising the particular output in the paper. -/
theorem explicit_orbit : ∃ f : V 2 → V 2, Allowed (10/21) f ∧ ∀ i, f ((C*Y) i) = Y i := by
  have c := (perm_iff T Y).mp all_perms
  rw [T,pad_L] at c
  obtain ⟨f,hf,e⟩ := extend (by norm_num : (0:ℝ) < 10/21) 0 (pad_zero (C*Y)) (pad_zero Y) c
  exact ⟨f,hf,fun i => by simpa using e i.succ⟩
end Dim.Five
