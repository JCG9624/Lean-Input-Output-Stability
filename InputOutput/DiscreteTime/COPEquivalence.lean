module
public import InputOutput.DiscreteTime.COPSeparation
public import InputOutput.DiscreteTime.Periodic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology InnerProductSpace
variable {N : ℕ} {h : Sig}

def ArbitrarilyLarge (h : Sig) := ∀ m : ℕ, ∃ N ≥ m, Nonempty (CPDual h N)

def Witness (h : Sig) (κ : ℝ) :=
  ∃ (φ : ℝ → ℝ) (d : Sig), φ 0 = 0 ∧ Continuous φ ∧ (∀ t, |φ t| ≤ κ) ∧
    (∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ κ*(b-a)) ∧
    FiniteEnergy (energy ℝ) d ∧
    ¬ FiniteEnergy (energy ℝ) (φ ∘ solve h φ 1 d) ∧
    Tendsto (φ ∘ solve h φ 1 d) atTop (𝓝 0)

variable {κ : ℝ}

/-- A prefix estimate holds on the actual unique trajectory, at every horizon. -/
theorem no_gain_of_output {φ : ℝ → ℝ} {d : Sig} (hz : φ 0 = 0)
    (sl : ∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ κ*(b-a))
    (hd : FiniteEnergy (energy ℝ) d)
    (bad : ¬ FiniteEnergy (energy ℝ) (φ ∘ solve h φ 1 d)) (hk : 0 < κ) (h0 : h 0 = 0) :
    ¬ Physical h κ := by
  obtain ⟨B,hB⟩ := hd
  rintro ⟨g,hg,est⟩
  have hs : Slope (fun s => φ s / κ) := by
    refine ⟨by simp [hz],?_,?_⟩
    · intro a b l
      exact div_le_div_of_nonneg_right (sub_nonneg.mp (sl a b l).1) hk.le
    intro a b l
    have he := (div_le_iff₀ hk).mpr (show φ b - φ a ≤ (b-a)*κ by
      rw [mul_comm]; exact (sl a b l).2)
    rw [sub_div] at he
    change a-φ a/κ ≤ b-φ b/κ
    linarith
  let s := solve h φ 1 d
  have eq : s - conv h (φ ∘ s) = d := by
    have q : DiscreteIQC.residual (conv h ∘ memory φ) 1 s = d :=
      (wellposed h h0 φ 1).right d
    funext i
    have e := congrFun q i
    change s i - (1:ℝ)*conv h (φ ∘ s) i = d i at e
    rw [one_mul] at e
    exact e
  apply bad
  refine ⟨g*B,?_⟩
  intro n
  let v : Vec n := fun i => s i.val
  have ed : v - sectionMap h n (φ ∘ v) = fun i => d i.val := by
    funext i
    have p := congrFun eq i.val
    rw [Pi.sub_apply,sections h n (φ ∘ s) i] at p
    exact p
  have l := est n φ hs v
  rw [ed,← en_vec] at l
  rw [en_vec]
  exact l.trans (mul_le_mul_of_nonneg_left (hB n) hg.le)

theorem Witness.no_gain (hw : Witness h κ) (hk : 0 < κ) (h0 : h 0 = 0) :
    ¬ Physical h κ := by
  obtain ⟨_,_,hz,_,_,sl,hd,bad,_⟩ := hw
  exact no_gain_of_output hz sl hd bad hk h0

/-- The four statements in the recovery theorem, plus the all-length version. -/
theorem equivalence (hk : 0 < κ) (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖) :
    (¬ Test (κ • h) ↔ ArbitrarilyLarge (κ • h)) ∧
    (ArbitrarilyLarge (κ • h) ↔ Witness h κ) ∧
    (Witness h κ ↔ ¬ Physical h κ) ∧
    (¬ Physical h κ ↔ ¬ Test (κ • h)) ∧
    (¬ Test (κ • h) ↔ ∀ n : ℕ, 0 < n → Nonempty (CPDual (κ • h) n)) := by
  have hs : Summable fun i => ‖(κ • h) i‖ := by
    simpa only [Pi.smul_apply,norm_smul] using hh.mul_left ‖κ‖
  have a := no_test_duals hs
  have b : (∀ n : ℕ, 0 < n → Nonempty (CPDual (κ • h) n)) → ArbitrarilyLarge (κ • h) :=
    fun hd m => ⟨m+1,Nat.le_succ _,hd _ (Nat.succ_pos _)⟩
  have c : ArbitrarilyLarge (κ • h) → Witness h κ := recoverCP hk h0 hh
  have d : Witness h κ → ¬ Physical h κ := fun hw => hw.no_gain hk h0
  have e := not_congr (physical_iff h hk h0 hh)
  exact ⟨⟨fun t => b (a t),fun t => e.mp (d (c t))⟩,
    ⟨c,fun t => b (a (e.mp (d t)))⟩,⟨d,fun t => c (b (a (e.mp t)))⟩,e,
    ⟨a,fun t => e.mp (d (c (b t)))⟩⟩

/-- Boundedness and decay can be imposed without changing existence. -/
theorem witness_iff (hk : 0 < κ) (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖) :
    Witness h κ ↔ ∃ (φ : ℝ → ℝ) (d : Sig), φ 0 = 0 ∧
      (∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ κ*(b-a)) ∧
      FiniteEnergy (energy ℝ) d ∧ ¬ FiniteEnergy (energy ℝ) (φ ∘ solve h φ 1 d) := by
  constructor
  · rintro ⟨φ,d,hz,_,_,sl,hd,bad,_⟩
    exact ⟨φ,d,hz,sl,hd,bad⟩
  rintro ⟨φ,d,hz,sl,hd,bad⟩
  exact (equivalence hk h0 hh).2.2.1.mpr (no_gain_of_output hz sl hd bad hk h0)

/-- Approximate periodic witnesses can be replaced by one infinite-time witness. -/
theorem periodic_iff (hk : 0 < κ) (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖) :
    Witness h κ ↔ Periodic.Approx (κ • h) (Periodic.scaled h hh κ) :=
  (equivalence hk h0 hh).2.2.1.trans (Periodic.physical_duality h hh hk h0)

end DiscreteIQC.IO.Recovery
