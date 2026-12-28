import Proposition7

/-! Unit-slope coordinates: y = physical output / k, h = k times the signed plant.
The allowed class is expressed by cyclic monotonicity after the loop transformation. -/
noncomputable section
namespace LiftCOP
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.OZF Finset
variable {d n : ℕ} {h : ℕ → ℝ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev MapD (d : ℕ) := Dim.V d → Dim.V d
def mem (f : MapD d) (x : Signal (E d)) : Signal (E d) :=
  fun t => WithLp.toLp 2 (f (x t).ofLp)
def ch (x : Signal (E d)) (i : Fin d) : Signal ℝ := fun t => x t i
def plant (h : ℕ → ℝ) (x : Signal (E d)) : Signal (E d) :=
  fun t => WithLp.toLp 2 (fun i => conv h (ch x i) t)
def Bound (h : ℕ → ℝ) (d : ℕ) (g : ℝ) :=
  ∀ f : MapD d, Dim.Allowed 1 f → ∀ s : Signal (E d), ∀ T : ℕ,
    en (energy (E d)) (mem f s) T ≤ g * en (energy (E d)) (s - plant h (mem f s)) T
def Stable (h : ℕ → ℝ) (D : Set ℕ) :=
  ∃ g : ℝ, 0 < g ∧ ∀ d ∈ D, Bound h d g
def ValidD (M : Block n) (d : ℕ) :=
  ∀ f : MapD d, Dim.Allowed 1 f → ∀ s : Fin n → Dim.V d,
    0 ≤ ∑ i, full M (fun t => f (s t) i) (fun t => s t i - f (s t) i)
def Strict (h : ℕ → ℝ) (M : Block n) := ∃ ε : ℝ, 0 < ε ∧
  ∀ ω b, density M (freqWindow (delays n) ω (H h ω b) b) ≤ -ε * ‖b‖^2
def TestD (h : ℕ → ℝ) (D : Set ℕ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ M : Block n, M.transpose = M ∧
    (∀ d ∈ D, ValidD M d) ∧ Strict h M

theorem splitEn (s : Signal (E d)) (N : ℕ) :
    en (energy (E d)) s N = ∑ i, en (energy ℝ) (ch s i) N := by
  simp only [en_eq_sum,EuclideanSpace.norm_sq_eq,ch]
  rw [sum_comm]

theorem plantGain (hh : Summable fun i => ‖h i‖) :
    GainSq (plant (d:=d) h) ((∑' i, ‖h i‖)^2) := by
  refine ⟨sq_nonneg _,fun s N => ?_⟩
  rw [splitEn,splitEn,mul_sum]
  exact sum_le_sum fun i _ => (conv_gain h hh).2 (ch s i) N

theorem replay {g : ℝ} (b : Bound h d g) (n : ℕ) : ValidD (P h n g) d := by
  intro f hf s
  let x : Signal (E d) := fun j => if hj : j < n then WithLp.toLp 2 (s ⟨j,hj⟩) else 0
  have a (j : Fin n) : (x j.val).ofLp = s j := by simp [x]
  have y (i : Fin d) : (fun j : Fin n => ch (mem f x) i j.val) =
      fun j : Fin n => f (s j) i := by
    funext j
    change f (x j.val).ofLp i = _
    rw [a]
  have e (i : Fin d) : (fun j : Fin n => ch (x - plant h (mem f x)) i j.val) =
      (fun j => s j i) - sectionMap h n (fun j => f (s j) i) := by
    funext j
    change (x j.val).ofLp i - conv h (ch (mem f x) i) j.val = _
    rw [a, sections h n _ j,y]
    rfl
  have z := b f hf x n
  rw [splitEn,splitEn] at z
  simp only [en_vec,y,e] at z
  simp only [value,sum_sub_distrib,← mul_sum]
  have iden (i : Fin d) : (fun j => f (s j) i) + (fun j => s j i - f (s j) i) =
      fun j => s j i := by funext j; simp
  simp only [iden]
  exact sub_nonneg.mpr z

theorem necessary {D : Set ℕ} (hh : Summable fun i => ‖h i‖) (st : Stable h D) :
    TestD h D := by
  obtain ⟨g,hg,b⟩ := st
  obtain ⟨N,hN,t⟩ := long_window h g
  exact ⟨N,hN,P h N g,symm h N g,fun d hd => replay (b d hd) N,
    N/2,by positivity,fdi h hh hg t.le⟩

theorem scaleAllowed {f : MapD d} (hf : Dim.Allowed 1 f) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Dim.Allowed 1 (fun v => t • f v) := by
  refine ⟨by simp [hf.1],?_⟩
  intro m s σ
  let y := f ∘ s
  have c : (∑ j, Dim.edge (y j) (y j) (y (σ j))) ≤ 0 := by
    have w (i : Fin m) : Dim.edge (y i) (y i) (y (σ i)) ≤
        (∑ k, (y (σ i) k)^2) / 2 - (∑ k, (y i k)^2) / 2 := by
      rw [sum_div,sum_div,← sum_sub_distrib]
      exact sum_le_sum fun k _ => by nlinarith [sq_nonneg (y i k - y (σ i) k)]
    refine (sum_le_sum (s:=univ) (fun i _ => w i)).trans ?_
    rw [sum_sub_distrib,Equiv.sum_comp σ (fun j => (∑ k, (y j k)^2)/2),sub_self]
  have a := hf.2 m s σ
  unfold Dim.cost at a ⊢
  refine le_trans (le_of_eq ?_) (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht a)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht (sub_nonneg.mpr hu)) c))
  simp only [Dim.edge,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [y]; ring

theorem pointBound {f : MapD d} (hf : Dim.Allowed 1 f) (v : E d) :
    ‖(WithLp.toLp 2 (f v.ofLp) : E d)‖^2 ≤ ‖v‖^2 := by
  have t := hf.2 2 ![v.ofLp,0] (Equiv.swap 0 1)
  simp [Dim.cost,Fin.sum_univ_two,hf.1,Dim.edge] at t
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  have h1 := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (v i - f v.ofLp i))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib] at h1
  simp only [mul_sub,sum_sub_distrib,← pow_two,mul_comm (f v.ofLp _) (v.ofLp _)] at t
  simp only [mul_assoc,← mul_sum] at h1
  nlinarith

theorem memGain {f : MapD d} (hf : Dim.Allowed 1 f) : GainSq (mem f) 1 := by
  refine ⟨zero_le_one,fun s N => ?_⟩
  rw [one_mul,en_eq_sum,en_eq_sum]
  exact sum_le_sum fun i _ => pointBound hf (s i)

variable (h) (f : MapD d)
def loop := plant h ∘ mem f

theorem pastD (h0 : h 0 = 0) (n : ℕ) (x y : Signal (E d))
    (he : ∀ i, i < n → x i = y i) : loop h f x n = loop h f y n := by
  ext i
  change conv h (ch (mem f x) i) n = conv h (ch (mem f y) i) n
  rw [conv_eval,conv_eval]
  apply sum_congr rfl
  intro j hj
  by_cases hz : j = 0
  · simp [hz,h0]
  have := mem_range.mp hj
  simp [ch,mem,he (n-j) (by omega)]

def solveD (t : ℝ) (u : Signal (E d)) : Signal (E d) :=
  WellFounded.fix (C:=fun _ => E d) Nat.lt_wfRel.wf fun n rec =>
    u n + t • loop h f (fun i => if hi : i < n then rec i hi else 0) n

theorem solveD_eq (h0 : h 0 = 0) (t : ℝ) (u : Signal (E d)) (n : ℕ) :
    solveD h f t u n = u n + t • loop h f (solveD h f t u) n := by
  unfold solveD
  rw [WellFounded.fix_eq]
  congr 2
  apply pastD h f h0
  intro i hi
  simp [hi]

def wp (h0 : h 0 = 0) (t : ℝ) : WellPosed (residual (loop h f) t) where
  solve := solveD h f t
  left x := by
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [solveD_eq h f h0, pastD h f h0 n _ x ih]
      simp [DiscreteIQC.residual]
  right u := by
    funext n
    change solveD h f t u n - t • loop h f (solveD h f t u) n = _
    rw [solveD_eq h f h0,add_sub_cancel_right]
  causal := by
    intro N u
    have he (n : ℕ) (hn : n < N) : solveD h f t (cut N u) n = solveD h f t u n := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rw [solveD_eq h f h0,solveD_eq h f h0 t u,
          pastD h f h0 n _ (solveD h f t u) (fun i hi => ih i hi (by omega))]
        simp [cut,hn]
    funext n
    by_cases hn : n < N
    · simp only [cut,ite_eq_left hn]; exact he n hn
    · simp [cut,hn]
end LiftCOP
