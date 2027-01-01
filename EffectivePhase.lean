import SCGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Proposition 5.2 — Effective single-frequency phase limitation

Delay coordinates with unit-circle variable z. The final theorem
is DiscreteIQC.Phase52.proposition_5_2. All angles are in radians.
The matrix uses the order (y,x) with the current sample first in each block.
The proof imports the project's OZF certificate and Seiler–Carrasco ordering.
-/
noncomputable section
namespace DiscreteIQC.Phase52
open Real Finset OZF
open scoped ComplexConjugate
set_option maxHeartbeats 1600000

/-! ## Angular geometry and the scalar quadratic in the trial amplitude -/
section
/-- Plant quadratic form at a single frequency. -/
def Q (a : ℝ) (b : ℂ) (c : ℝ) (w : ℂ) : ℝ :=
  a - 2 * (b*w).re + c * ‖w‖^2

lemma small {a c : ℝ} {b : ℂ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ‖b‖ ≤ √(a*c)) (w : ℂ) : 0 ≤ Q a b c w := by
  have h₁ := (le_abs_self _).trans (Complex.abs_re_le_norm (b*w))
  rw [norm_mul] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right h (norm_nonneg w))
  rw [sqrt_mul ha] at h₂
  unfold Q
  nlinarith only [h₂,sq_nonneg (√a-√c*‖w‖),sq_sqrt ha,
    congrArg (fun x : ℝ => x * ‖w‖^2) (sq_sqrt hc)]

/-- A one-sided quadratic test, including zero diagonal blocks. -/
lemma discriminant {a c x : ℝ} (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 ≤ s → 0 ≤ a + 2*s*x + c*s^2) : -√(a*c) ≤ x := by
  by_contra! hn
  have hx : 0 < -x := by linarith [sqrt_nonneg (a*c)]
  have ha : 0 ≤ a := by simpa using h 0 le_rfl
  have lt : a*c < x^2 := by
    nlinarith [sq_sqrt (mul_nonneg ha hc),sqrt_nonneg (a*c)]
  rcases hc.eq_or_lt with rfl|hp
  · have g := h ((a+1)/(-x)) (by positivity)
    have e := div_mul_cancel₀ (a+1) hx.ne'
    nlinarith only [g,e,ha]
  have g := mul_nonneg (h (-x/c) (div_nonneg hx.le hp.le)) hp.le
  field_simp at g
  nlinarith

/-- Probe the negative real axis with an offset of min(d, π - |arg b|).
The clipping prevents wrapping and the strict norm gap rules out clipping
after the discriminant estimate. No minimising modulus is required. -/
lemma angle {a c d : ℝ} {b : ℂ}
    (hc : 0 ≤ c) (hd : 0 < d) (hd' : 2*d < π)
    (test : ∀ u v : ℝ, |v| * cot d ≤ u → 0 ≤ Q a b c (-⟨u,v⟩))
    (hb : √(a*c) < ‖b‖) :
    |b.arg| + arccos (√(a*c) / ‖b‖) ≤ π-d := by
  have nb : 0 < ‖b‖ := (sqrt_nonneg _).trans_lt hb
  let t := |b.arg|
  let e := min d (π-t)
  have ht : 0 ≤ t := abs_nonneg _
  have he : 0 ≤ e := le_min hd.le (sub_nonneg.mpr (Complex.abs_arg_le_pi b))
  have ed : e ≤ d := min_le_left _ _
  have et : e ≤ π-t := min_le_right _ _
  have se := sin_nonneg_of_nonneg_of_le_pi he (by linarith)
  have sd := sin_pos_of_pos_of_lt_pi hd (by linarith)
  have bound : -√(a*c) ≤ ‖b‖ * cos (t+e) := by
    apply discriminant hc
    intro s hs
    have hse := mul_nonneg hs se
    have hcot : s*sin e*cot d ≤ s*cos e := by
      rw [cot_eq_cos_div_sin,← mul_div_assoc,div_le_iff₀ sd]
      have g := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ d-e by linarith) (by linarith)
      rw [sin_sub] at g
      nlinarith only [mul_nonneg hs g]
    have re : ‖b‖ * cos t = b.re := by
      simp [t,cos_abs,Complex.norm_mul_cos_arg]
    have im : ‖b‖ * sin t = |b.im| := by
      rw [← Complex.norm_mul_sin_arg b,abs_mul,abs_of_nonneg (norm_nonneg b)]
      have h : sin t = |sin b.arg| := by
        have st := sin_nonneg_of_nonneg_of_le_pi ht (Complex.abs_arg_le_pi b)
        calc
          sin t = |sin t| := (abs_of_nonneg st).symm
          _ = _ := by
            unfold t
            rcases le_total 0 b.arg with h|h
            · rw [abs_of_nonneg h]
            rw [abs_of_nonpos h,sin_neg,abs_neg]
      rw [h]
    rw [cos_add,mul_sub,← mul_assoc,← mul_assoc ‖b‖ (sin t),re,im]
    have aux (v : ℝ) (hv : |v| = s*sin e) (hiv : b.im*v=|b.im| *(s*sin e)) :
        0 ≤ a+2*s*(b.re*cos e-|b.im| *sin e)+c*s^2 := by
      have g := test (s*cos e) v (by rw [hv]; exact hcot)
      have nv : v^2 = (s*sin e)^2 := by rw [← hv,sq_abs]
      simp only [Q,mul_neg,Complex.neg_re,Complex.mul_re,norm_neg,
        ← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at g
      rw [hiv,← pow_two v,nv] at g
      nlinarith only [g,congrArg (fun x : ℝ => c*s^2*x) (sin_sq_add_cos_sq e)]
    rcases le_total 0 b.im with h|h
    · exact aux _ (abs_of_nonneg hse) (by rw [abs_of_nonneg h])
    exact aux (-(s*sin e)) (by rw [abs_neg,abs_of_nonneg hse])
      (by rw [abs_of_nonpos h]; ring)
  have r0 : 0 ≤ √(a*c)/‖b‖ := by positivity
  have r1 : √(a*c)/‖b‖ < 1 := (div_lt_one nb).mpr hb
  have ct : arccos (√(a*c)/‖b‖) ≤ π-(t+e) := by
    by_contra! bad
    have g := cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ π-(t+e))
      (arccos_le_pi _) bad
    rw [cos_pi_sub,cos_arccos (by linarith) r1.le,div_lt_iff₀ nb] at g
    nlinarith
  have pos : 0 < arccos (√(a*c)/‖b‖) := arccos_pos.mpr r1
  have de : e = d := by
    rcases le_total d (π-t) with g|g
    · exact min_eq_left g
    have eq : e = π-t := min_eq_right g
    linarith
  change t + _ ≤ _
  linarith
end

/-! ## Orthogonality of the two harmonics and the DC component -/
section
def cis (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

lemma cis_add (t u : ℝ) : cis (t+u) = cis t * cis u := by
  simp [cis,add_mul,Complex.exp_add]

lemma cis_pow (t : ℝ) (j : ℕ) : cis t ^ j = cis (j*t) := by
  simp [cis,← Complex.exp_nat_mul,mul_assoc]

lemma unit_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The averaging variable runs once over all p roots. The actual frequency
index r enters the delay vector, so the argument also works for nonreduced r. -/
lemma geom {p : ℕ} {d : ℝ} (e : p*d = π) (hd : 0 < d) (hu : 2*d < π)
    (j : ℕ) (hj : j=1 ∨ j=2) :
    ∑ t ∈ range p, (cis (2*d)^t)^j = 0 := by
  let x := cis (2*d)^j
  have ne : x ≠ 1 := by
    intro he
    have eq := congrArg Complex.re he
    dsimp [x] at eq
    rw [cis_pow,cis,Complex.exp_ofReal_mul_I_re] at eq
    have hn : 0 < j*d ∧ j*d < π := by
      rcases hj with rfl|rfl <;> constructor <;> norm_num <;> linarith
    have g := sin_pos_of_pos_of_lt_pi hn.1 hn.2
    rw [show (j:ℝ)*(2*d)=2*(j*d) by ring,cos_two_mul] at eq
    nlinarith [sin_sq_add_cos_sq (j*d)]
  have xp : x^p=1 := by
    unfold x
    rw [cis_pow,cis_pow,show (p:ℝ)*(j*(2*d))=j*(2*π) by rw [← e];ring,
      ← cis_pow,cis,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I,one_pow]
  have g := geom_sum_mul x p
  rw [xp,sub_self] at g
  have h := (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr ne)
  simpa only [x,← pow_mul,Nat.mul_comm] using h

lemma prodWave (z f g : ℂ) (u v : ℝ) (hz : ‖z‖=1) :
    2*(((z*f).re+u)*((z*g).re+v)) =
      (conj f*g).re+2*u*v+(z*(2*v*f+2*u*g)).re+(z^2*(f*g)).re := by
  have h : z.re*z.re+z.im*z.im=1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat]
  linear_combination (f.re*g.re+f.im*g.im)*h

lemma average {p : ℕ} {d : ℝ} (e : p*d = π) (hd : 0 < d) (hu : 2*d < π)
    (f g : ℂ) (u v : ℝ) :
    2*(∑ t ∈ range p, (((cis (2*d)^t*f).re+u)*((cis (2*d)^t*g).re+v))) =
    (p:ℝ)*((conj f*g).re+2*u*v) := by
  have sum (j : ℕ) (hj : j=1 ∨ j=2) (a : ℂ) :
      ∑ t ∈ range p, ((cis (2*d)^t)^j*a).re=0 := by
    rw [← Complex.re_sum,← sum_mul,geom e hd hu j hj,zero_mul,Complex.zero_re]
  have h1 := sum 1 (Or.inl rfl) (2*v*f+2*u*g)
  simp only [pow_one] at h1
  rw [mul_sum]
  have pw (t : ℕ) := prodWave (cis (2*d)^t) f g u v (by simp [norm_pow,unit_cis])
  simp_rw [pw]
  rw [sum_add_distrib,sum_add_distrib,h1,sum 2 (Or.inr rfl),sum_const,card_range,
    nsmul_eq_mul,add_zero,add_zero]
end

/-! ## A single translation for all samples, including the origin -/
section
lemma translate {ι : Type} (s : Finset ι) (y x : ι → ℝ)
    (ord : ∀ i j, 0 ≤ (y i-y j)*(x i-x j)) {β : ℝ} (hb : 0 < β) :
    ∃ h : ℝ, ∀ i ∈ s, 0 ≤ (y i-h)*(x i+β*h) := by
  rcases s.eq_empty_or_nonempty with h|h
  · exact ⟨0, by simp [h]⟩
  obtain ⟨j,_,hj⟩ := exists_max_image s (fun i => min (y i) (-x i/β)) h
  let k := min (y j) (-x j/β)
  refine ⟨k, fun i hi => ?_⟩
  have g : k ≤ max (y i) (-x i/β) := by
    rcases le_or_gt (y j) (y i) with l|l
    · exact (min_le_left _ _).trans (l.trans (le_max_left _ _))
    have hji := nonneg_of_mul_nonneg_right (ord j i) (sub_pos.mpr l)
    exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right
      (neg_le_neg (sub_nonneg.mp hji)) hb.le).trans (le_max_right _ _))
  have t := (Multi.Explicit.between_iff _ _ _).mp ⟨hj i hi,g⟩
  rw [show x i+β*k=(k- -x i/β)*β by rw [sub_mul,div_mul_cancel₀ _ hb.ne'];ring,
    ← mul_assoc]
  exact mul_nonneg t hb.le

lemma anchored {N : ℕ} (y x : Vec N) (h β : ℝ)
    (ord : ∀ i j, 0 ≤ (y i-y j)*(x i-x j))
    (g : ∀ i, 0 ≤ (y i-h)*(x i+β*h)) :
    K (fun i => y i + -h) (fun i => x i + β*h) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [anchor_zero,anchor_succ,zero_sub,sub_zero,neg_mul_neg,
      add_sub_add_right_eq_sub,zero_mul]
  all_goals first | exact le_rfl | exact ord _ _ | simpa [sub_eq_add_neg] using g _
end

/-! ## The asymmetric block and its exact period average -/
section
variable {N p : ℕ} {d : ℝ}

def tap (ω : ℝ) (i : Fin N) := cis (-ω*i.val)

/-- The symbol ψ* M ψ, with ψ indexed by increasing delays. -/
def symbol (M : Mat N) (ω : ℝ) : ℂ :=
  ∑ i, ∑ j, conj (tap ω i) * tap ω j * M i j

def wave (d ω : ℝ) (f : ℂ) (u : ℝ) (t : ℕ) : Vec N :=
  fun i => (cis (2*d)^t*(tap ω i*f)).re + u

lemma block_value (A B C : Mat N) (y x : Vec N) :
    full (Matrix.fromBlocks A B B.transpose C) y x =
      cross A y y + 2*cross B x y + cross C x x := by
  rw [full,quad,Matrix.fromBlocks_mulVec]
  trans dotProduct y (A.mulVec y+B.mulVec x) +
    dotProduct x (B.transpose.mulVec y+C.mulVec x)
  · unfold dotProduct
    rw [Fintype.sum_sum_type]
    rfl
  rw [dotProduct_add,dotProduct_add,← cross_eq,← cross_eq,← cross_eq,← cross_eq,
    ← cross_swap B x y]
  ring

lemma cross_avg (e : p*d=π) (hd : 0<d) (hu : 2*d<π)
    (M : Mat N) (ω : ℝ) (f g : ℂ) (u v : ℝ) :
    2*(∑ t ∈ range p, cross M (wave d ω g v t) (wave d ω f u t)) =
    (p:ℝ)*((symbol M ω * (conj f*g)).re + 2*u*v*(symbol M 0).re) := by
  have lin (i j : Fin N) :
      2*(∑ t ∈ range p, wave d ω f u t i * wave d ω g v t j * M i j) =
      (p:ℝ)*(((conj (tap ω i)*tap ω j*M i j)*(conj f*g)).re +
        2*u*v*(conj (tap 0 i)*tap 0 j*M i j).re) := by
    unfold wave
    rw [← sum_mul,← mul_assoc,average e hd hu,map_mul]
    have zero (k : Fin N) : tap 0 k=1 := by simp [tap,cis]
    rw [zero,zero,map_one,one_mul,one_mul,Complex.ofReal_re]
    rw [show conj (tap ω i)*tap ω j*(M i j:ℂ)*(conj f*g) =
      conj (tap ω i)*conj f*(tap ω j*g)*M i j by ring,Complex.mul_re _ (M i j:ℂ),
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  unfold cross symbol
  rw [sum_comm]
  simp only [sum_mul,Complex.re_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simpa only [mul_sum] using lin i j

lemma full_avg (e : p*d=π) (hd : 0<d) (hu : 2*d<π)
    (A B C : Mat N) (ω : ℝ) (f g : ℂ) (u v : ℝ) :
    2*(∑ t ∈ range p, full (Matrix.fromBlocks A B B.transpose C)
      (wave d ω f u t) (wave d ω g v t)) =
    (p:ℝ)*((symbol A ω).re*‖f‖^2 + 2*(symbol B ω*(conj f*g)).re +
      (symbol C ω).re*‖g‖^2 +
      2*((symbol A 0).re*u^2+2*(symbol B 0).re*u*v+(symbol C 0).re*v^2)) := by
  simp_rw [block_value]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,mul_add,mul_add,
    cross_avg e hd hu]
  have aux := cross_avg e hd hu B ω f g u v
  rw [show 2*(2*(∑ t ∈ range p, cross B (wave d ω g v t) (wave d ω f u t))) =
    2*((p:ℝ)*((symbol B ω*(conj f*g)).re+2*u*v*(symbol B 0).re)) by rw [aux],
    cross_avg e hd hu, mul_comm (conj f) f,mul_comm (conj g) g,Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re (symbol C ω),Complex.ofReal_re,Complex.ofReal_im]
  ring
end

/-! ## Applying copositivity to the translated windows -/
section
variable {N p r : ℕ} {d β : ℝ}

lemma ordered_windows (e : p*d=π) (hd : 0<d) (hu : 2*d<π)
    (hb : 0<β) (N r : ℕ) (u v : ℝ) (h : |v| * cot d ≤ u) :
    ∃ k : ℝ, ∀ t ∈ range p,
      K (wave (N:=N) d (2*r*d) 1 (-k) t)
        (wave d (2*r*d) ⟨u,v⟩ (β*k) t) := by
  let Y (l : ℕ × Fin N) := wave d (2*r*d) 1 0 l.1 l.2
  let X (l : ℕ × Fin N) := wave d (2*r*d) ⟨u,v⟩ 0 l.1 l.2
  let n (l : ℕ × Fin N) : ℤ := (l.1:ℤ) - r * (l.2.val:ℤ)
  let ang (l : ℕ × Fin N) : ℝ := 0 + 2 * (n l:ℝ) * d
  have expid (l : ℕ × Fin N) :
      cis (2*d)^l.1 * tap (2*r*d) l.2 = cis (ang l) := by
    rw [tap,cis_pow,← cis_add]
    congr 1
    unfold ang n
    push_cast
    ring
  have yy (l) : Y l = cos (ang l) := by
    unfold Y wave
    rw [mul_one,add_zero,expid,cis,Complex.exp_ofReal_mul_I_re]
  have xx (l) : X l = u*cos (ang l)-v*sin (ang l) := by
    unfold X wave
    rw [← mul_assoc,add_zero,expid,Complex.mul_re,cis,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    ring
  have ord (l m) : 0 ≤ (Y l-Y m)*(X l-X m) := by
    rw [yy,yy,xx,xx]
    exact Multi.SC.sufficient hd hu e h (n l) (n m)
  obtain ⟨k,hk⟩ := translate (range p ×ˢ (univ : Finset (Fin N))) Y X ord hb
  refine ⟨k,fun t ht => ?_⟩
  have hh := anchored (fun i => Y (t,i)) (fun i => X (t,i)) k β
    (fun i j => ord (t,i) (t,j)) (fun i => hk (t,i) (mem_product.mpr ⟨ht,mem_univ _⟩))
  unfold wave
  simpa only [Y,X,wave,add_zero] using hh

def value (A B C : Mat N) (ω : ℝ) (w : ℂ) :=
  Q (symbol A ω).re (symbol B ω) (symbol C ω).re w

variable {A B C : Mat N}

/-- Convert the actual anchored COP tests into an inequality on the three
Laurent polynomials by averaging the real quadratic form. -/
lemma nonneg_avg (e : p*d=π) (hd : 0<d) (hu : 2*d<π)
    (cert : Certificate (Matrix.fromBlocks A B B.transpose C))
    (ω : ℝ) (f g : ℂ) (u v : ℝ)
    (good : ∀ t ∈ range p, K (wave (N:=N) d ω f u t) (wave d ω g v t)) :
    0 ≤ (symbol A ω).re*‖f‖^2 + 2*(symbol B ω*(conj f*g)).re +
      (symbol C ω).re*‖g‖^2 +
      2*((symbol A 0).re*u^2+2*(symbol B 0).re*u*v+(symbol C 0).re*v^2) := by
  have hp : 0 < (p:ℝ) := pos_of_mul_pos_left (e.symm ▸ pi_pos : 0 < (p:ℝ)*d) hd.le
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← full_avg e hd hu]
  exact mul_nonneg (by norm_num) (sum_nonneg fun i hi => (full_iff _).mpr cert _ _ (good i hi))

lemma axes (e : p*d=π) (hd : 0<d) (hu : 2*d<π)
    (cert : Certificate (Matrix.fromBlocks A B B.transpose C)) (ω : ℝ) :
    0 ≤ (symbol A ω).re ∧ 0 ≤ (symbol C ω).re := by
  have z : wave (N:=N) d ω 0 0 = fun _ => 0 := by
    funext t i; simp [wave]
  have az (i : Fin (N+1)) : anchor (0 : Vec N) i = 0 := by
    cases i using Fin.cases <;> simp
  constructor
  · have g := nonneg_avg e hd hu cert ω 1 0 0 0 (by
      intro t _ i j
      simp only [z,az,sub_self,mul_zero,le_refl])
    simpa using g
  have g := nonneg_avg e hd hu cert ω 0 1 0 0 (by
    intro t _ i j
    simp only [z,az,sub_self,zero_mul,le_refl])
  simpa using g

/-- The forbidden sector follows from one anchored translation shared by
all the windows. No assumption at other nonzero frequencies is required. -/
theorem sector (e : p*d=π) (hd : 0<d) (hu : 2*d<π)
    (cert : Certificate (Matrix.fromBlocks A B B.transpose C))
    (hb : 0<β) (dc : value A B C 0 (β:ℂ) < 0)
    (r : ℕ) (u v : ℝ) (h : |v| * cot d ≤ u) :
    0 ≤ value A B C (2*r*d) (-⟨u,v⟩) := by
  obtain ⟨k,hk⟩ := ordered_windows e hd hu hb N r u v h
  have g := nonneg_avg e hd hu cert (2*r*d) 1 ⟨u,v⟩ (-k) (β*k) hk
  simp only [map_one,one_mul,norm_one,one_pow,mul_one] at g
  unfold value Q at dc ⊢
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im] at dc
  rw [mul_neg,Complex.neg_re,norm_neg]
  nlinarith only [g,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) dc.le]
end

/-! ## Statement in delay coordinates and real DC hypothesis -/
section
variable {N : ℕ}

/-- In delay coordinates, the j-th tap is z^(-j), z = exp(iω). -/
theorem tap_z (ω : ℝ) (j : Fin N) :
    tap ω j = (cis ω) ^ (-(j.val : ℤ)) := by
  rw [zpow_neg,zpow_natCast,cis_pow,tap,neg_mul,mul_comm ω]
  simp [cis,Complex.exp_neg]

/-- The plant test at DC is the real window test on (1,-β). -/
theorem dc_value (A B C : Mat N) (β : ℝ) :
    value A B C 0 (β:ℂ) =
      full (Matrix.fromBlocks A B B.transpose C) 1 (fun _ => -β) := by
  have const (M : Mat N) (u v : ℝ) :
      cross M (fun _ => u) (fun _ => v) = v*u*(symbol M 0).re := by
    simp [cross,symbol,tap,cis,Complex.re_sum,mul_sum]
  rw [block_value]
  change _ = cross A (fun _ => 1) (fun _ => 1) +
    2*cross B (fun _ => -β) (fun _ => 1) + cross C (fun _ => -β) (fun _ => -β)
  rw [const,const,const,value,Q,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- Proposition 5.2, both branches. P is represented by its three blocks.
No restriction on N relative to p. A and C may even be nonsymmetric,
since their skew parts vanish on the real quadratic form. The result
holds for all natural grid indices r; use the reduced denominator p
for the strongest bound. β is α-H(1) in the paper. -/
theorem proposition_5_2 {A B C : Mat N} {β : ℝ}
    (cert : Certificate (Matrix.fromBlocks A B B.transpose C))
    (hb : 0 < β)
    (dc : full (Matrix.fromBlocks A B B.transpose C) 1 (fun _ => -β) < 0)
    (p r : ℕ) (hp : 3 ≤ p) :
    let ω := 2*π*r/p
    let a := (symbol A ω).re
    let b := symbol B ω
    let c := (symbol C ω).re
    (√(a*c) < ‖b‖ → |b.arg| + arccos (√(a*c)/‖b‖) ≤ π - π/p) ∧
    (‖b‖ ≤ √(a*c) → ∀ w : ℂ, 0 ≤ Q a b c w) := by
  have pp : (3:ℝ) ≤ p := by exact_mod_cast hp
  have pos : (0:ℝ)<p := by linarith
  have hd : 0 < π/p := div_pos pi_pos pos
  have e : (p:ℝ)*(π/p)=π := mul_div_cancel₀ _ pos.ne'
  have hu : 2*(π/p) < π := by nlinarith
  have dc' : value A B C 0 (β:ℂ) < 0 := by rwa [dc_value]
  dsimp only
  rw [show 2*π*r/(p:ℝ)=2*r*(π/p) by ring]
  obtain ⟨ha,hc⟩ := axes e hd hu cert (2*r*(π/p))
  exact ⟨angle hc hd hu (sector e hd hu cert hb dc' r), small ha hc⟩

#print axioms proposition_5_2
end

end DiscreteIQC.Phase52
