import Theorem6Explicit
noncomputable section
namespace Multi.SC
open Real
set_option maxHeartbeats 1000000

def test (a b u : ℝ) := sin u * (a * sin u + b * cos u)
def pair (a b x y : ℝ) := (cos x - cos y) *
  ((a*cos x - b*sin x) - (a*cos y - b*sin y))

theorem factor (a b x y : ℝ) :
    pair a b x y = 4 * sin ((x-y)/2)^2 * test a b ((x+y)/2) := by
  unfold pair test
  rw [show a*cos x-b*sin x-(a*cos y-b*sin y) =
    a*(cos x-cos y)-b*(sin x-sin y) by ring, cos_sub_cos,sin_sub_sin]
  ring

def Ordered (d a b δ : ℝ) := ∀ i j : ℤ,
  0 ≤ pair a b (δ+2*i*d) (δ+2*j*d)

variable {a b d δ : ℝ}

theorem allTests (hd : 0 < d) (hd' : 2*d < π) (o : Ordered d a b δ)
    (t : ℤ) : 0 ≤ test a b (δ+t*d) := by
  have aux (i j : ℤ) (e : i+j=t) (ne : sin (((i:ℝ)-j)*d) ≠ 0) :
      0 ≤ test a b (δ+t*d) := by
    have h := o i j
    rw [← e,Int.cast_add]
    rw [factor,
        show (δ+2*i*d+(δ+2*j*d))/2 = δ+((i:ℝ)+j)*d by ring,
        show (δ+2*i*d-(δ+2*j*d))/2 = ((i:ℝ)-j)*d by ring] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  by_cases h : sin (t*d) = 0
  · apply aux (t-1) 1 (by omega)
    push_cast
    intro z
    have r := sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2*d) hd'
    rw [show 2*d = t*d-((t:ℝ)-1-1)*d by ring,sin_sub,h,z] at r
    simp at r
  apply aux t 0 (by omega)
  simpa using h

theorem lower (hd : 0 < d) (hd' : 2*d < π) (hb : 0 ≤ b)
    (o : Ordered d a b δ) : b*cot d ≤ a := by
  let t : ℤ := ⌊δ/d⌋ + 1
  let u := (t:ℝ)*d-δ
  have hu : 0 < u := by
    have h := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (δ/d))
    unfold u t
    push_cast
    linarith
  have le : u ≤ d := by
    have h := (le_div_iff₀ hd).mp (Int.floor_le (δ/d))
    unfold u t
    push_cast
    linarith
  have su := sin_pos_of_pos_of_lt_pi hu (by linarith)
  have sd := sin_pos_of_pos_of_lt_pi hd (by linarith)
  have h := allTests hd hd' o (-t)
  rw [test,Int.cast_neg,show δ + -(t:ℝ)*d = -u by unfold u; ring,sin_neg,cos_neg] at h
  have hf := nonpos_of_mul_nonneg_right h (neg_lt_zero.mpr su)
  have w := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ d-u) (by linarith)
  rw [sin_sub] at w
  rw [cot_eq_cos_div_sin,← mul_div_assoc,div_le_iff₀ sd]
  apply le_of_mul_le_mul_right _ su
  nlinarith only [mul_nonneg hb w, mul_nonpos_of_nonpos_of_nonneg hf sd.le]

theorem necessary (hd : 0 < d) (hd' : 2*d < π) (o : Ordered d a b δ) :
    |b| *cot d ≤ a := by
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h]; exact lower hd hd' h o
  rw [abs_of_nonpos h]
  apply lower (δ := -δ) hd hd' (neg_nonneg.mpr h)
  intro i j
  have w := o (-i) (-j)
  rw [show -δ+2*i*d = -(δ+2*((-i:ℤ):ℝ)*d) by push_cast;ring,
      show -δ+2*j*d = -(δ+2*((-j:ℤ):ℝ)*d) by push_cast;ring,pair,
      cos_neg,cos_neg,sin_neg,sin_neg,neg_mul_neg,neg_mul_neg]
  exact w

theorem inside (hd : 0 < d) (hd' : 2*d < π) (h : |b| * cot d ≤ a)
    {u : ℝ} (l : d ≤ u) (r : u ≤ π-d) : 0 ≤ test a b u := by
  have su := sin_pos_of_pos_of_lt_pi (by linarith : 0 < u) (by linarith)
  have sd := sin_pos_of_pos_of_lt_pi hd (by linarith)
  rw [cot_eq_cos_div_sin,← mul_div_assoc,div_le_iff₀ sd] at h
  have g := mul_le_mul_of_nonneg_right h su.le
  apply mul_nonneg su.le
  apply nonneg_of_mul_nonneg_right _ sd
  rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg hb] at g
    have w := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ u+d) (by linarith)
    rw [sin_add] at w
    nlinarith only [g,mul_nonneg hb w]
  rw [abs_of_nonpos hb] at g
  have w := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ u-d) (by linarith)
  rw [sin_sub] at w
  nlinarith only [g,mul_nonneg (neg_nonneg.mpr hb) w]

theorem sufficient {p : ℕ} (hd : 0 < d) (hd' : 2*d < π) (e : p*d = π)
    (h : |b| * cot d ≤ a) : Ordered d a b 0 := by
  have hp : 0 < (p:ℤ) := by
    have : 0 < (p:ℝ) := pos_of_mul_pos_left (e.symm ▸ pi_pos : 0 < (p:ℝ)*d) hd.le
    exact_mod_cast this
  intro i j
  rw [factor,show (0+2*i*d+(0+2*j*d))/2 = ((i+j:ℤ):ℝ)*d by push_cast; ring]
  apply mul_nonneg (by positivity)
  generalize i+j = t
  let r := t % p
  let q := t / p
  have he : (t:ℝ)*d = r*d+q*π := by
    have eq : (r:ℝ)+p*(q:ℝ) = (t:ℝ) := by exact_mod_cast Int.emod_add_mul_ediv t (p:ℤ)
    rw [← eq,← e];ring
  rw [he,test,sin_add_int_mul_pi,cos_add_int_mul_pi,
    show (-1:ℝ)^q*sin (r*d)*(a*((-1:ℝ)^q*sin (r*d))+b*((-1:ℝ)^q*cos (r*d))) =
      ((-1:ℝ)^q)^2*test a b (r*d) by unfold test; ring]
  apply mul_nonneg (sq_nonneg _)
  by_cases hr : r = 0
  · simp [test,hr]
  have l : (1:ℝ) ≤ r := by
    have : 0 ≤ r := Int.emod_nonneg _ hp.ne'
    exact_mod_cast (show (1:ℤ) ≤ r by omega)
  have u : (r:ℝ)+1 ≤ p := by
    have : r < (p:ℤ) := Int.emod_lt_of_pos _ hp
    exact_mod_cast (show r+1 ≤ (p:ℤ) by omega)
  apply inside hd hd' h
  · nlinarith
  nlinarith
end Multi.SC
