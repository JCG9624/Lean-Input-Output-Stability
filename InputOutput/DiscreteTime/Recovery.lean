module
public import InputOutput.DiscreteTime.RecoveryChain
public import InputOutput.DiscreteTime.RecoveryExtract
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology
variable {h : Sig}

/-- Countable interpolation by bounded ramps. -/
def ramp (y x : Sig) (s : ℝ) (i : ℕ) := max (-1) (min (y i) (s-x i))
def envelope (y x : Sig) (s : ℝ) := sSup (Set.range (ramp y x s))

theorem interpolate {y x : Sig} (ho : Ordered y x) (hy : y 0 = 0) (hx : x 0 = 0)
    (hb : ∀ i, |y i| ≤ 1) : Slope (envelope y x) ∧ (∀ t, |envelope y x t| ≤ 1) ∧
      envelope y x ∘ (y+x) = y := by
  have bd (s) : ∀ z ∈ Set.range (ramp y x s), z ≤ 1 := by
    rintro _ ⟨i,rfl⟩
    exact max_le (by norm_num) ((min_le_left _ _).trans (abs_le.mp (hb i)).2)
  have lo (s i) : ramp y x s i ≤ envelope y x s := le_csSup ⟨1,bd s⟩ ⟨i,rfl⟩
  have up (s b) (H : ∀ i, ramp y x s i ≤ b) : envelope y x s ≤ b := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    exact H i
  have eq (i) : envelope y x (y i+x i) = y i := by
    apply le_antisymm
    · apply up
      intro j
      apply max_le (abs_le.mp (hb i)).1
      apply min_le_iff.mpr
      rcases le_or_gt (y j) (y i) with l|l
      · exact Or.inl l
      right
      have hl : x i ≤ x j := by
        by_contra! m
        exact (not_lt_of_ge (ho j i)) (mul_neg_of_pos_of_neg (sub_pos.mpr l) (sub_neg.mpr m))
      linarith
    apply le_trans _ (lo _ i)
    simp [ramp]
  refine ⟨⟨by simpa [hy,hx] using eq 0,?_,?_⟩,?_,funext eq⟩
  · intro a b hab
    apply up
    intro i
    exact (max_le_max le_rfl (min_le_min le_rfl (by linarith : a - x i ≤ b - x i))).trans (lo b i)
  · intro a b hab
    change a - envelope y x a ≤ b - envelope y x b
    suffices e : envelope y x b ≤ envelope y x a + (b-a) by linarith
    apply up
    intro i
    have l := lo a i
    unfold ramp at l ⊢
    obtain ⟨p,q⟩ := max_le_iff.mp l
    apply max_le (by linarith)
    rcases min_le_iff.mp q with h₁|h₂
    · exact (min_le_left _ _).trans (by linarith)
    exact (min_le_right _ _).trans (by linarith)
  intro t
  exact abs_le.mpr ⟨(le_max_left _ _).trans (lo t 0),csSup_le (Set.range_nonempty _) (bd t)⟩

theorem continuous_slope {ψ : ℝ → ℝ} (hs : Slope ψ) : Continuous ψ := by
  rw [Metric.continuous_iff]
  intro a ε he
  refine ⟨ε,he,?_⟩
  intro b hb
  rw [Real.dist_eq,abs_lt] at hb ⊢
  rcases le_total a b with p|p
  · have q : a-ψ a ≤ b-ψ b := hs.2.2 p
    constructor <;> linarith [hs.2.1 p]
  have q : b-ψ b ≤ a-ψ a := hs.2.2 p
  constructor <;> linarith [hs.2.1 p]


/-- A single function and disturbance. Both quantifiers precede all energy horizons.
The output is the project's unique feedback response from rest. -/
theorem recover {κ : ℝ} (hk : 0 < κ) (h0 : h 0 = 0)
    (hh : Summable fun i => ‖h i‖) (hd : UnboundedDual (κ • h)) :
    ∃ (φ : ℝ → ℝ) (d : Sig), φ 0 = 0 ∧ Continuous φ ∧ (∀ t, |φ t| ≤ κ) ∧
      (∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ κ*(b-a)) ∧
      FiniteEnergy (energy ℝ) d ∧
      ¬ FiniteEnergy (energy ℝ) (φ ∘ solve h φ 1 d) ∧
      Tendsto (φ ∘ solve h φ 1 d) atTop (𝓝 0) := by
  have hs : Summable fun i => ‖(κ • h) i‖ := by
    simpa only [Pi.smul_apply,norm_smul] using hh.mul_left ‖κ‖
  obtain ⟨y,x,ho,hy,hx,hb,ht,hg,hd'⟩ := chain hs (extract hs hd)
  obtain ⟨hψ,hbound,heq⟩ := interpolate ho hy hx hb
  let ψ := envelope y x
  let φ := fun s => κ * ψ s
  let d := res (κ • h) y x
  have out : memory φ (y+x) = κ • y := by
    funext i
    exact congrArg (fun u : ℝ => κ*u) (congrFun heq i)
  have eq : DiscreteIQC.residual (conv h ∘ memory φ) 1 (y+x) = d := by
    have hc : conv h (κ • y) = conv (κ • h) y := by
      funext n
      rw [conv_eval,conv_eval]
      apply sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    funext i
    change (y+x) i - (1:ℝ) * conv h (memory φ (y+x)) i = _
    rw [out,hc,one_mul]; rfl
  have sol : solve h φ 1 d = y+x := by
    rw [← eq]; exact (wellposed h h0 φ 1).left _
  have Y : φ ∘ solve h φ 1 d = κ • y := by rw [sol]; exact out
  refine ⟨φ,d,?_,continuous_const.mul (continuous_slope hψ),?_,?_,⟨2,hd'⟩,?_,?_⟩
  · change κ * envelope y x 0 = 0
    rw [hψ.1,mul_zero]
  · intro t
    unfold φ
    rw [abs_mul,abs_of_pos hk]
    exact mul_le_of_le_one_right hk.le (hbound t)
  · intro a b hab
    have l : a-ψ a ≤ b-ψ b := hψ.2.2 hab
    unfold φ
    rw [← mul_sub]
    exact ⟨mul_nonneg hk.le (sub_nonneg.mpr (hψ.2.1 hab)),
      mul_le_mul_of_nonneg_left (by linarith) hk.le⟩
  · rw [Y]
    rintro ⟨B,hB⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (B/κ^2)
    obtain ⟨m,hm⟩ := hg n
    have l : E (κ • y) m ≤ B := hB m
    rw [esmul,mul_comm] at l
    exact (not_lt_of_ge l) ((div_lt_iff₀ (by positivity)).mp (hn.trans_le hm))
  rw [Y]
  change Tendsto (fun i => κ*y i) atTop (𝓝 0)
  simpa using (tendsto_const_nhds (x:=κ)).mul ht

end DiscreteIQC.IO.Recovery
