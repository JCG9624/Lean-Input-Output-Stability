import InputOutput.DiscreteTime.COPEquivalence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
noncomputable section
namespace Peak
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset Filter
open scoped Topology
set_option maxHeartbeats 1500000

abbrev Pair := Sig × Sig
def mass (h : Sig) (m : ℕ) := ∑' k, ‖h (k+m)‖
def part (h y : Sig) (i m : ℕ) := ∑ j ∈ range m, h j * y (i+j)
def Graph (s y : Sig) := (∀ i, 0 ≤ y i * (s i-y i)) ∧
  ∀ i j, 0 ≤ (y i-y j)*((s i-y i)-(s j-y j))
def Box (p : Pair) := p.1 0 = 1 ∧ Graph p.1 p.2 ∧ ∀ i, |p.1 i| ≤ 1
def Approx (h : Sig) (N : ℕ) (a : ℝ) (p : Pair) :=
  p.1 0 = 1 ∧ Graph p.1 p.2 ∧ (∀ i, |p.1 i| ≤ 1+a) ∧
  ∀ i m : ℕ, i+m ≤ N → |p.1 i - part h p.2 i m| ≤ mass h m * (1+a) + a
def Past (h : Sig) := ∃ p : Pair, Box p ∧ ∀ i m, |p.1 i - part h p.2 i m| ≤ mass h m

variable {h s y : Sig}
theorem mass_nn (h : Sig) (m) : 0 ≤ mass h m := tsum_nonneg fun _ => norm_nonneg _
theorem mass_lim (h : Sig) : Tendsto (mass h) atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun k => ‖h k‖)
theorem mass_eq (hh : Summable fun k => ‖h k‖) (m) :
    (∑ j ∈ range m, |h j|) + mass h m = mass h 0 := by
  simpa [mass,Real.norm_eq_abs] using hh.sum_add_tsum_nat_add m

theorem coord {x z : ℝ} (a : 0 ≤ z*(x-z)) : |z| ≤ |x| := by
  apply (sq_le_sq).mp; nlinarith [sq_nonneg (x-z)]
theorem gr {φ : ℝ → ℝ} (hf : Slope φ) (s : Sig) : Graph s (φ ∘ s) := by
  have f (a b : ℝ) : 0 ≤ (φ a-φ b)*((a-φ a)-(b-φ b)) := by
    rcases le_total a b with l|l
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf.2.1 l)) (sub_nonpos.mpr (hf.2.2 l))
    exact mul_nonneg (sub_nonneg.mpr (hf.2.1 l)) (sub_nonneg.mpr (hf.2.2 l))
  exact ⟨fun i => by simpa [hf.1] using f (s i) 0,fun i j => f _ _⟩

theorem Graph.realize (g : Graph s y) (b : ∀ i, |s i| ≤ 1) :
    ∃ φ, Slope φ ∧ ∀ i, φ (s i) = y i := by
  let v : Sig := fun n => Nat.casesOn (motive := fun _ => ℝ) n 0 y
  let x : Sig := fun n => Nat.casesOn (motive := fun _ => ℝ) n 0 (fun i => s i-y i)
  have o : Ordered v x := by
    intro i j
    cases i <;> cases j <;> simp [Compat,v,x] <;> first | apply g.1 | apply g.2 | (rename_i n; nlinarith [g.1 n])
  have l : ∀ i, |v i| ≤ 1 := by
    rintro (_|i)
    · simp [v]
    exact (coord (g.1 i)).trans (b i)
  obtain ⟨hf,_,e⟩ := interpolate o rfl rfl l
  refine ⟨_,hf,fun i => ?_⟩
  have z := congrFun e (i+1)
  change envelope v x (y i + (s i-y i)) = y i at z
  rwa [add_sub_cancel] at z

def Gain (h : Sig) := ∃ g : ℝ, 0 < g ∧ ∀ φ, Slope φ → ∀ s : Sig, ∀ n,
    E s n ≤ g * E (s - conv h (φ ∘ s)) n

theorem robust_sig (h : Sig) : Robust h ↔ ∃ g : ℝ, 0 < g ∧ ∀ φ, Slope φ →
    ∀ s : Sig, ∀ n, E (φ ∘ s) n ≤ g * E (s - conv h (φ ∘ s)) n := by
  have eq (φ : ℝ → ℝ) (s : Sig) (n : ℕ) :
      E (s-conv h (φ ∘ s)) n = IO.sq ((fun i : Fin n => s i.val) -
        sectionMap h n (φ ∘ fun i => s i.val)) := by
    rw [E,en_vec]
    congr 1
    funext i
    exact congrArg (s i.val - ·) (sections h n (φ ∘ s) i)
  constructor
  · rintro ⟨g,hg,p⟩
    refine ⟨g,hg,fun φ hf s n => ?_⟩
    rw [eq,E,en_vec]
    exact p n φ hf (fun i => s i.val)
  rintro ⟨g,hg,p⟩
  refine ⟨g,hg,fun n φ hf v => ?_⟩
  have a := p φ hf (pad v) n
  rw [eq,E,en_vec] at a
  simp only [Function.comp_apply,padAt] at a
  exact a

theorem gain_iff (hh : Summable fun k => ‖h k‖) : Gain h ↔ Robust h := by
  rw [robust_sig]
  constructor
  · rintro ⟨g,hg,p⟩
    refine ⟨g,hg,fun φ hf s n => le_trans ?_ (p φ hf s n)⟩
    rw [esq,esq]
    exact sum_le_sum fun i _ => sq_le_sq.mpr (coord ((gr hf s).1 i))
  rintro ⟨g,hg,p⟩
  let H := (∑' k, ‖h k‖)^2
  have hn : 0 ≤ H := sq_nonneg _
  refine ⟨2+2*H*g,by positivity,fun φ hf s n => ?_⟩
  let v := conv h (φ ∘ s)
  have l := eadd (s-v) v n
  rw [sub_add_cancel] at l
  have a : E v n ≤ H * E (φ ∘ s) n := (conv_gain h hh).2 _ _
  have u := a.trans (mul_le_mul_of_nonneg_left (p φ hf s n) hn)
  change E s n ≤ _ * E (s-v) n
  change E v n ≤ H * (g * E (s-v) n) at u
  linarith

end Peak
