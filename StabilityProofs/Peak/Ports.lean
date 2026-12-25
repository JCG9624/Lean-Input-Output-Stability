import StabilityProofs.Peak.FinitePeak
noncomputable section
namespace Peak
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset Filter
open scoped Topology
set_option maxHeartbeats 1500000
variable {h s y : Sig}
def Allowed (κ : ℝ) (φ : ℝ → ℝ) := φ 0 = 0 ∧
  ∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ κ*(b-a)

def Loop (h : Sig) (φ : ℝ → ℝ) (u v x s : Sig) :=
  x = u + φ ∘ s ∧ s = v + conv h x

def TwoPort (h : Sig) (κ : ℝ) (offset : Bool) :=
  ∃ g : ℝ, 0 < g ∧ ∀ φ, Allowed κ φ → ∃ b : ℝ, 0 ≤ b ∧ (offset = false → b = 0) ∧
    ∀ u v x s, Loop h φ u v x s → ∀ n, E x n + E s n ≤ g*(E u n + E v n)+b

variable {κ : ℝ}
theorem allowed_unit (hk : 0 < κ) {φ : ℝ → ℝ} (a : Allowed κ φ) :
    Slope (fun t => φ t / κ) := by
  refine ⟨by simp [a.1],fun i j l => div_le_div_of_nonneg_right
    (sub_nonneg.mp (a.2 i j l).1) hk.le,?_⟩
  intro i j l
  have e := (div_le_iff₀ hk).mpr (show φ j - φ i ≤ (j-i)*κ by rw [mul_comm]; exact (a.2 i j l).2)
  rw [sub_div] at e
  change i - φ i/κ ≤ j - φ j/κ
  linarith

theorem ports_of_gain (hk : 0 < κ) (hh : Summable fun j => ‖h j‖)
    (p : Physical h κ) (o : Bool) : TwoPort h κ o := by
  obtain ⟨g,hg,q⟩ := (robust_sig _).mp ((IO.normalize h hk).mp p)
  let H := (∑' k, ‖h k‖)^2
  have hn : 0 ≤ H := sq_nonneg _
  let K := 2+2*κ^2*g*(2+2*H)
  have kn : 0 < K := by unfold K; positivity
  refine ⟨K+2+2*H*K,by positivity,fun φ a => ⟨0,le_rfl,fun _ => rfl,?_⟩⟩
  intro u v x s w n
  let f := fun t => φ t / κ
  have ec : conv (κ • h) (f ∘ s) = conv h (φ ∘ s) := by
    funext i
    rw [conv_eval,conv_eval]
    apply sum_congr rfl
    intro j _
    simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,f]
    field_simp
  have e : s-conv (κ • h) (f ∘ s) = v + conv h u := by
    rw [ec]
    have l := w.2
    rw [w.1,map_add] at l
    exact sub_eq_iff_eq_add.mpr (by rw [add_assoc];exact l)
  have c : φ ∘ s = κ • (f ∘ s) := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,f]
    field_simp
  have b := q f (allowed_unit hk a) s n
  rw [e] at b
  have cu : E (conv h u) n ≤ H * E u n := (conv_gain h hh).2 _ _
  have cx : E (conv h x) n ≤ H * E x n := (conv_gain h hh).2 _ _
  have d : E (v+conv h u) n ≤ (2+2*H)*(E u n + E v n) := by
    linarith only [eadd v (conv h u) n,cu,enn u n,mul_nonneg hn (enn v n)]
  have l := eadd u (φ ∘ s) n
  rw [← w.1] at l
  rw [c,esmul] at l
  have j : E x n ≤ K*(E u n+E v n) := by
    unfold K
    linarith only [l,enn v n,mul_le_mul_of_nonneg_left
      (b.trans (mul_le_mul_of_nonneg_left d hg.le)) (sq_nonneg κ)]
  have t := eadd v (conv h x) n
  rw [← w.2] at t
  linarith only [j,t,cx,mul_le_mul_of_nonneg_left j hn,enn u n]

theorem twoPort_iff (hk : 0 < κ) (hz : h 0 = 0) (hh : Summable fun j => ‖h j‖)
    (o : Bool) : TwoPort h κ o ↔ ∃ N, ¬ Window (κ • h) N := by
  constructor
  · rintro ⟨g,hg,q⟩
    apply (energy_iff hk hz hh).mp
    rintro φ z sl d ⟨D,hD⟩
    obtain ⟨b,_,_,p⟩ := q φ ⟨z,sl⟩
    let s := solve h φ 1 d
    have l : Loop h φ 0 d (φ ∘ s) s := by
      refine ⟨(zero_add _).symm,funext fun i => ?_⟩
      have a := solve_eq h hz φ 1 d i
      rw [one_mul] at a
      exact a
    refine ⟨g*D+b,fun n => ?_⟩
    have a := p _ _ _ _ l n
    have e : E (0 : Sig) n = 0 := by simp [esq]
    rw [e,zero_add] at a
    exact (le_add_of_nonneg_right (enn s n)).trans (a.trans
      (add_le_add (mul_le_mul_of_nonneg_left (hD n) hg.le) le_rfl))
  intro w
  exact ports_of_gain hk hh ((absolute_iff hk hh).mpr w) o

/-- Each graph comparison is a disjunction of linear constraints. -/
theorem linear_orders {N : ℕ} (x y : Vec N) :
    K x y ↔ ∀ i j, (anchor x i ≤ anchor x j ∧ anchor y i ≤ anchor y j) ∨
                    (anchor x j ≤ anchor x i ∧ anchor y j ≤ anchor y i) := by
  unfold K
  simp only [mul_nonneg_iff,sub_nonneg,sub_nonpos,or_comm]
end Peak
