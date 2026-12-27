import SCGeometry
noncomputable section
namespace Multi.SC
open Real DiscreteIQC DiscreteIQC.OZF DiscreteIQC.IO DiscreteIQC.IO.Periodic
open Explicit
set_option maxHeartbeats 1500000
variable {p : ℕ}

def step (p : ℕ) := π / p
def index (m i : Fin p) : ℤ := m.val * (delays p i : ℤ)
def angle (m i : Fin p) (δ : ℝ) := δ + 2 * index m i * step p
def wave (m : Fin p) (δ : ℝ) : Vec p := fun i => cos (angle m i δ)
def partner (m : Fin p) (δ a b : ℝ) : Vec p :=
  fun i => a*cos (angle m i δ) - b*sin (angle m i δ)

theorem spacing (hp : 3 ≤ p) :
    0 < step p ∧ 2*step p < π ∧ (p:ℝ)*step p = π := by
  have h : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  unfold step
  have hp' : 0 < (p:ℝ) := by linarith
  refine ⟨by positivity,?_,mul_div_cancel₀ _ hp'.ne'⟩
  rw [← mul_div_assoc,div_lt_iff₀ hp']
  nlinarith [pi_pos]

theorem cover {m : Fin p} (hm : m.val.Coprime p) (δ : ℝ) (t : ℤ) :
    ∃ i : Fin p, ∃ q : ℤ, angle m i δ = δ+2*t*step p+q*(2*π) := by
  obtain ⟨a,b,e⟩ := hm.isCoprime
  have hp : 0 < p := Nat.zero_lt_of_lt m.isLt
  have hpz : 0 < (p:ℤ) := by exact_mod_cast hp
  let r := (a*t) % (p:ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg _ hpz.ne'
  have hr' : r < (p:ℤ) := Int.emod_lt_of_pos _ hpz
  let i : Fin p := ⟨p-1-r.toNat,by omega⟩
  have hi : (delays p i : ℤ) = r := by unfold delays i; simp only; omega
  let q := -(b*t + m.val*((a*t)/(p:ℤ)))
  have eq : index m i = t + q*p := by
    unfold index q
    rw [hi]
    have er : r + (p:ℤ)*(a*t/(p:ℤ)) = a*t := Int.emod_add_mul_ediv _ _
    linear_combination t * e + (m.val:ℤ) * er
  refine ⟨i,q,?_⟩
  unfold angle step
  rw [eq]
  push_cast
  field_simp
  ring

theorem finiteOrder {m : Fin p} (hm : m.val.Coprime p) (δ a b : ℝ)
    :
    (∀ i j, 0 ≤ pair a b (angle m i δ) (angle m j δ)) ↔ Ordered (step p) a b δ := by
  constructor
  · intro h t u
    obtain ⟨i,q,e⟩ := cover hm δ t
    obtain ⟨j,r,f⟩ := cover hm δ u
    have w := h i j
    rw [pair,e,f,cos_add_int_mul_two_pi,cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi,sin_add_int_mul_two_pi] at w
    exact w
  intro h i j
  exact h (index m i) (index m j)

theorem varying {m : Fin p} (hp : 3 ≤ p) (hm : m.val.Coprime p) :
    Vary (wave m 0) := by
  obtain ⟨i,q,e⟩ := cover hm 0 0
  obtain ⟨j,r,f⟩ := cover hm 0 1
  have ⟨l,u,_⟩ := spacing hp
  refine ⟨i,j,?_⟩
  simp only [wave,e,f,cos_add_int_mul_two_pi,Int.cast_zero,Int.cast_one,mul_zero,
    zero_mul,zero_add,mul_one]
  rw [← zero_add ((q:ℝ)*(2*π)),cos_add_int_mul_two_pi]
  exact (cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) u.le (by linarith)).ne'

variable [NeZero p] {h : ℕ → ℝ}
omit [NeZero p] in
theorem tone_exp (m i : Fin p) :
    Grid.tone m i = Complex.exp ((angle m i 0 : ℂ)*Complex.I) := by
  rw [Grid.tone,Grid.root,← Complex.exp_nat_mul]
  unfold angle step index
  push_cast
  congr 1
  ring

theorem response_formula (hh : Summable fun j => ‖h j‖) (m : Fin p) (δ α : ℝ) :
    residual (circ h hh p) α (wave m δ) =
      partner m δ ((response h (Grid.grid m)).re - α) (response h (Grid.grid m)).im := by
  have er : Complex.re ∘ Grid.tone m = wave m 0 := by
    ext i; simp only [Function.comp_apply,tone_exp,Complex.exp_ofReal_mul_I_re,wave]
  have ei (i) : (Grid.tone m i).im = sin (angle m i 0) := by
    rw [tone_exp,Complex.exp_ofReal_mul_I_im]
  have ew : wave m δ = cos δ • (Complex.re ∘ Grid.tone m) -
      sin δ • (Complex.im ∘ Grid.tone m) := by
    ext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,er,wave,Function.comp_apply,ei,
      angle,zero_add,cos_add]
  ext i
  have r := congrArg Complex.re (Grid.eig hh m i)
  have s := congrArg Complex.im (Grid.eig hh m i)
  simp only [liftC,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,
    Complex.ofReal_im,Complex.I_im,Complex.add_im,Complex.mul_im,mul_zero,
    mul_one,sub_zero,add_zero,zero_add] at r s
  rw [Multi.res,ew,map_sub,map_smul,map_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,r,s]
  have re : (Grid.tone m i).re = cos (angle m i 0) := congrFun er i
  simp only [partner,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,re,ei,
    angle,zero_add,cos_add,sin_add]
  ring
end Multi.SC
