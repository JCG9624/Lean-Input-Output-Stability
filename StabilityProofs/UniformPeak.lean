import StabilityProofs.PeakBridge
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Finset Filter
open scoped Topology
noncomputable section
namespace Andrey
set_option maxHeartbeats 1000000

abbrev V := Fin 10 → ℝ
abbrev W := V × V

def Slope (κ : ℝ) (φ : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ ∀ a b : ℝ, a ≤ b → φ a ≤ φ b ∧ φ b - φ a ≤ κ * (b-a)

def Inc (κ a b : ℝ) := |2*b-κ*a| ≤ κ*|a|

theorem Inc.bounds {κ a b : ℝ} (h : Inc κ a b) (ha : 0 ≤ a) :
    0 ≤ b ∧ b ≤ κ*a := by
  unfold Inc at h
  rw [abs_of_nonneg ha,abs_le] at h
  constructor <;> linarith

theorem Slope.inc {κ : ℝ} {φ : ℝ → ℝ} (h : Slope κ φ) (a b : ℝ) :
    Inc κ (a-b) (φ a-φ b) := by
  unfold Inc
  rcases le_total a b with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr l),abs_le]
    obtain ⟨u,v⟩ := h.2 _ _ l
    constructor <;> linarith
  rw [abs_of_nonneg (sub_nonneg.mpr l),abs_le]
  obtain ⟨u,v⟩ := h.2 _ _ l
  constructor <;> linarith

def Graph (κ : ℝ) (s y : V) := s 9 = 0 ∧ y 9 = 0 ∧
  ∀ i j, Inc κ (s i-s j) (y i-y j)

def ix (i : ℕ) : Fin 10 := ⟨i%10,Nat.mod_lt _ (by decide)⟩
def err (s y : V) (i : Fin 7) : ℝ :=
  10*s (ix (i.val+2)) + 18*s (ix (i.val+1)) + 9*s (ix i.val) -
    (11*y (ix (i.val+1)) + 6*y (ix i.val))

def Bad (κ q : ℝ) (s y : V) := Graph κ s y ∧ 0 ≤ s 8 ∧
  (∀ i : Fin 10, q^(8-i.val) * (s i)^2 ≤ (s 8)^2) ∧
  (∀ i : Fin 7, (err s y i)^2 ≤ (1-q)*(s 8)^2)

theorem bad_scale {κ q : ℝ} {s y : V} (g : Graph κ s y)
    (p : ∀ i : Fin 10, q^(8-i.val) * (s i)^2 ≤ (s 8)^2)
    (r : ∀ i : Fin 7, (err s y i)^2 ≤ (1-q)*(s 8)^2)
    (c : ℝ) (hc : 0 ≤ c*s 8) : Bad κ q (c • s) (c • y) := by
  refine ⟨⟨by simp [g.1],by simp [g.2.1],?_⟩,hc,?_,?_⟩
  · intro i j
    have h := g.2.2 i j
    unfold Inc at *
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub]
    rw [mul_left_comm 2 c,mul_left_comm κ c,← mul_sub,abs_mul,abs_mul,mul_left_comm κ]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · intro i
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (p i) (sq_nonneg _)
  intro i
  rw [show err (c • s) (c • y) i = c*err s y i by
    simp only [err,Pi.smul_apply,smul_eq_mul]; ring]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [mul_left_comm (1-q)]
  exact mul_le_mul_of_nonneg_left (r i) (sq_nonneg _)

theorem exclude_one {κ : ℝ} (hk : κ < 73/34) {s y : V}
    (hn : ‖(s,y)‖ = 1) (h : Bad κ 1 s y) : False := by
  obtain ⟨⟨a,b,g⟩,hp,p,r⟩ := h
  have sl (i j) (l : s i ≤ s j) : y i ≤ y j ∧ y j - y i ≤ κ*(s j-s i) := by
    obtain ⟨u,v⟩ := (g j i).bounds (sub_nonneg.mpr l)
    exact ⟨sub_nonneg.mp u,v⟩
  have peak (i) : |s i| ≤ s 8 := abs_le_of_sq_le_sq (by simpa using p i) hp
  have pos : 0 < s 8 := by
    by_contra! he
    have sz (i) : s i = 0 := abs_nonpos_iff.mp ((peak i).trans he)
    have yz (i) : y i = 0 := by
      have e := (sl i 9 (by rw [sz i,a])).1
      have f := (sl 9 i (by rw [sz i,a])).1
      linarith
    rw [show (s,y) = (0 : W) from Prod.ext (funext sz) (funext yz),norm_zero] at hn
    exact zero_ne_one hn
  have zero (i) : err s y i = 0 := by
    have l := r i
    simp only [sub_self,zero_mul] at l
    nlinarith
  exact nineSample s y κ hk a b sl
    (sub_eq_zero.mp (zero 0)) (sub_eq_zero.mp (zero 1)) (sub_eq_zero.mp (zero 2))
    (sub_eq_zero.mp (zero 3)) (sub_eq_zero.mp (zero 4)) (sub_eq_zero.mp (zero 5))
    (sub_eq_zero.mp (zero 6)) pos peak

theorem bad_closed (κ : ℝ) :
    IsClosed {u : ℝ × W | Bad κ u.1 u.2.1 u.2.2} := by
  simp only [Bad,Graph,Inc,err,Set.ofPred_and,Set.ofPred_forall]
  repeat' first | apply IsClosed.inter | (apply isClosed_iInter; intro i)
  all_goals first | apply isClosed_eq <;> fun_prop | apply isClosed_le <;> fun_prop

def Gap (κ q : ℝ) := ∀ (s y : V), Graph κ s y → s 8 ≠ 0 →
  (∃ i : Fin 10, (s 8)^2 < q^(8-i.val) * (s i)^2) ∨
  (∃ i : Fin 7, (1-q)*(s 8)^2 < (err s y i)^2)

/-- Projection of the compact set of normalised failures excludes a neighbourhood of one. -/
theorem uniform_gap {κ : ℝ} (hk : κ < 73/34) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ Gap κ q := by
  let S : Set (ℝ × W) := (Set.Icc 0 1 ×ˢ Metric.sphere 0 1) ∩
    {u | Bad κ u.1 u.2.1 u.2.2}
  have hs : IsCompact S :=
    (isCompact_Icc.prod (isCompact_sphere _ _)).inter_right (bad_closed κ)
  have hc := (hs.image continuous_fst).isClosed
  have h1 : (1:ℝ) ∉ Prod.fst '' S := by
    rintro ⟨⟨q,s,y⟩,⟨⟨_,hn⟩,hb⟩,eq⟩
    change q = 1 at eq
    subst q
    apply exclude_one hk _ hb
    simpa using hn
  obtain ⟨l,u,⟨hl,hu⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.isOpen_compl.mem_nhds h1)
  obtain ⟨q,hq,hq1⟩ := exists_between (max_lt hl zero_lt_one)
  obtain ⟨hlq,hq0⟩ := max_lt_iff.mp hq
  refine ⟨q,hq0,hq1,?_⟩
  intro s y g h8
  by_contra! h
  have nz : (s,y) ≠ (0 : W) := fun e => h8 (congrArg (fun p : W => p.1 8) e)
  let t := ‖(s,y)‖⁻¹
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr nz)
  let c := if 0 ≤ s 8 then t else -t
  have he : |c| = t := by unfold c; split <;> simp [abs_of_pos ht]
  have hpos : 0 ≤ c*s 8 := by
    unfold c
    split
    · exact mul_nonneg ht.le (by assumption)
    · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht.le) (by linarith)
  have hn : (c • s,c • y) ∈ Metric.sphere (0 : W) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    change ‖c • (s,y)‖ = 1
    rw [norm_smul,Real.norm_eq_abs,he]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)
  exact sub (show q ∈ Set.Ioo l u from ⟨hlq,hq1.trans hu⟩)
    ⟨(q,c • s,c • y),⟨⟨⟨hq0.le,hq1.le⟩,hn⟩,bad_scale g h.1 h.2 c hpos⟩,rfl⟩

end Andrey
