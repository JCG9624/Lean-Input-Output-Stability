module
public import InputOutput.DiscreteTime.IOConverse
import Mathlib.Tactic.Ring

/-! Periodic tests for scalar real convolution. All gains here are squared.
The plant is normalised as in IOConverse. -/
@[expose] public noncomputable section
namespace DiscreteIQC.IO.Periodic
open scoped Fin.NatCast
open OZF Finset Filter
variable {N p : ℕ} (h : ℕ → ℝ)

def bound (v : Vec p) := ∑ i, ‖v i‖

theorem bd (v : Vec p) (i : Fin p) : ‖v i‖ ≤ bound v :=
  single_le_sum (f := fun j => ‖v j‖) (fun _ _ => norm_nonneg _) (mem_univ i)

theorem series (hh : Summable fun k => ‖h k‖) (f : ℕ → ℝ) (M : ℝ)
    (hf : ∀ k, ‖f k‖ ≤ M) : Summable (fun k => h k * f k) :=
  .of_norm_bounded (hh.mul_right M) (fun k => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf k) (norm_nonneg _))

theorem remainder (hh : Summable fun k => ‖h k‖) (f : ℕ → ℝ) (M : ℝ)
    (hf : ∀ k, ‖f k‖ ≤ M) (n : ℕ) :
    ‖(∑' k, h k * f k) - ∑ k : Fin (n+1), h k.val * f k.val‖ ≤ tailMass h n * M := by
  rw [Fin.sum_univ_eq_sum_range (fun k => h k * f k),
    ← (series h hh f M hf).sum_add_tsum_nat_add (n+1),add_sub_cancel_left]
  have ht := ((summable_nat_add_iff (n+1)).mpr hh).mul_right M
  have hb (k : ℕ) : ‖h (k+(n+1)) * f (k+(n+1))‖ ≤ ‖h (k+(n+1))‖ * M := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
  have hs := ((summable_nat_add_iff (n+1)).mpr (series h hh f M hf)).norm
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb ht).trans_eq tsum_mul_right)

variable (hh : Summable fun k => ‖h k‖)

/-- Steady-state cyclic convolution, summing the entire impulse response. -/
def circ (hh : Summable fun k => ‖h k‖) (p : ℕ) [NeZero p] : Vec p →ₗ[ℝ] Vec p where
  toFun y i := ∑' k : ℕ, h k * y (i - (k : Fin p))
  map_add' y z := by
    ext i
    simp only [Pi.add_apply,mul_add]
    exact (series h hh (fun k => y (i - (k : Fin p))) _ (fun _ => bd y _)).tsum_add
      (series h hh (fun k => z (i - (k : Fin p))) _ (fun _ => bd z _))
  map_smul' a y := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm (h _) a,tsum_mul_left]

variable (A : Vec N →ₗ[ℝ] Vec N)

def D : Matrix (Fin N) (Idx N) ℝ :=
  Matrix.of fun i => Sum.elim (LinearMap.toMatrix' (LinearMap.id - A) i)
    (fun j => if i = j then 1 else 0)

def Y (N : ℕ) : Matrix (Fin N) (Idx N) ℝ :=
  Matrix.of fun i => Sum.elim (fun j => if i = j then 1 else 0) (fun _ => 0)

def P (g : ℝ) : Block N :=
  g • ((D A).transpose * D A) - (Y N).transpose * Y N

theorem symm (g : ℝ) : (P A g).transpose = P A g := by
  simp [P,Matrix.transpose_mul]

theorem value (g : ℝ) (y x : Vec N) :
    full (P A g) y x = g * sq (y + x - A y) - sq y := by
  have hd : (D A).mulVec (Sum.elim y x) = y + x - A y := by
    have he := LinearMap.toMatrix'_mulVec (LinearMap.id - A) y
    funext i
    change (∑ j : Idx N, D A i j * Sum.elim y x j) = _
    rw [Fintype.sum_sum_type]
    simp only [D,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
    change ((LinearMap.toMatrix' (LinearMap.id - A)).mulVec y i + _) = _
    rw [he]
    simp [ite_mul]; ring
  have hy : (Y N).mulVec (Sum.elim y x) = y := by
    funext i; simp [Y,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,ite_mul]
  rw [full,quad,P,Matrix.sub_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,dotProduct_sub,dotProduct_smul,Matrix.dotProduct_mulVec,
    Matrix.dotProduct_mulVec _ (Y N).transpose,Matrix.vecMul_transpose,Matrix.vecMul_transpose,hd,hy]
  simp [dotProduct,sq,pow_two]

def Pass (g : ℝ) := ∀ φ, Slope φ → ∀ s : Vec N,
  sq (φ ∘ s) ≤ g * sq (s - A (φ ∘ s))

theorem pass_iff (g : ℝ) : Pass A g ↔ Certificate (P A g) := by
  rw [← full_iff]
  constructor
  · intro hp y x hk
    have he : interp y x ∘ (y+x) = y := by
      funext i
      exact interp_eq hk i.succ
    have ht := hp _ (interp_slope hk) (y+x)
    rw [he] at ht
    rw [value]
    exact sub_nonneg.mpr ht
  · intro hv φ hφ s
    have ht := hv _ _ (graph hφ s)
    rw [value,show (φ ∘ s) + (fun i => s i - φ (s i)) = s by ext; simp] at ht
    exact sub_nonneg.mp ht

def liftC (y : Fin N → ℂ) (i : Fin N) :=
  (A (Complex.re ∘ y) i : ℂ) + (A (Complex.im ∘ y) i : ℂ) * Complex.I

def error (y x : Fin N → ℂ) (i : Fin N) := y i + x i - liftC A y i

theorem complex_value (g : ℝ) (y x : Fin N → ℂ) :
    density (P A g) (Sum.elim y x) =
      g * (∑ i, ‖error A y x i‖^2) - ∑ i, ‖y i‖^2 := by
  rw [density_split]
  have e (f : ℂ → ℝ) : (fun i => f (Sum.elim y x i)) = Sum.elim (f ∘ y) (f ∘ x) := by
    funext i; cases i <;> rfl
  rw [e Complex.re,e Complex.im,← full,← full,value,value]
  simp only [Complex.sq_norm,Complex.normSq_apply]
  simp only [sum_add_distrib,sq,
    Pi.sub_apply,Pi.add_apply,Function.comp_apply,
    error,liftC,Complex.I_re,Complex.I_im,mul_zero,mul_one,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,add_zero,pow_two]
  ring_nf

theorem wrap (i : Fin p) [NeZero p] (k : Fin (i.val+1)) :
    i - (k.val : Fin p) = back i k := by
  have he : ((i.val - k.val : ℕ) : Fin p) = back i k := (back i k).cast_val_eq_self
  rw [sub_eq_iff_eq_add,← he,← Nat.cast_add,Nat.sub_add_cancel (by omega),Fin.cast_val_eq_self]

theorem cclose [NeZero p] (v : Fin p → ℂ) (M : ℝ) (hv : ∀ j, ‖v j‖ = M)
    (i : Fin p) :
    ‖liftC (circ h hh p) v i - ∑ k : Fin (i.val+1), (h k.val : ℂ) * v (back i k)‖
    ≤ tailMass h i.val * M := by
  let f := fun k : ℕ => (h k : ℂ) * v (i - (k : Fin p))
  have hn (k : ℕ) : ‖f k‖ = ‖h k‖ * M := by simp only [f,norm_mul,Complex.norm_real,hv]
  have hs : Summable (fun k => ‖f k‖) := by simp only [hn]; exact hh.mul_right M
  have he : liftC (circ h hh p) v i = ∑' k, f k := by
    apply Complex.ext
    · rw [Complex.re_tsum hs.of_norm]
      simp [f,liftC,circ]
    · rw [Complex.im_tsum hs.of_norm]
      simp [f,liftC,circ]
  have hf (k : Fin (i.val+1)) : (h k.val : ℂ) * v (back i k) = f k.val := by
    simp only [f,wrap i k]
  simp only [he,hf,Fin.sum_univ_eq_sum_range f,← hs.of_norm.sum_add_tsum_nat_add (i.val+1),
    add_sub_cancel_left]
  have ht := norm_tsum_le_tsum_norm (f := fun k => f (k+(i.val+1))) ((summable_nat_add_iff (i.val+1)).mpr hs)
  simpa only [hn,tsum_mul_right,tailMass] using ht

/-- Four times the sum of squared impulse-response tails, before division by p. -/
def cost (p : ℕ) := 4 * ∑ i : Fin p, tailMass h i.val ^ 2

/-- A positive periodic gap larger than the boundary error gives a strict full-block FDI. -/
theorem finite_test [NeZero p] {g : ℝ} (hg : 0 < g)
    (hp : Pass (circ h hh p) g) (ht : g * cost h p < (p : ℝ)) : Test h := by
  let L := circ h hh p
  refine ⟨p,NeZero.pos p,P L g,symm L g,(pass_iff L g).mp hp,
    p - g * cost h p,sub_pos.mpr ht,Eventually.of_forall ?_⟩
  intro ω b
  let y := fun i : Fin p => phase ω ^ delays p i * b
  let x := fun i : Fin p => phase ω ^ delays p i * (response h ω * b - b)
  change density _ (Sum.elim y x) ≤ _
  rw [complex_value]
  have hy (i : Fin p) : ‖y i‖ = ‖b‖ := by simp [y,norm_pow,phase_norm]
  have hb (i : Fin p) : ‖error L y x i‖^2 ≤ 4 * (tailMass h i.val ^ 2 * ‖b‖^2) := by
    have h1 : ‖IO.error h y x i‖ ≤ tailMass h i.val * ‖b‖ := by
      unfold y x
      rw [error_eval,norm_mul,norm_pow,phase_norm,one_pow,one_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (tail_bound h hh ω i.val) (norm_nonneg _)
    have h2 := cclose h hh y ‖b‖ hy i
    have h3 : ‖error L y x i‖ ≤ 2 * (tailMass h i.val * ‖b‖) := by
      rw [two_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ k : Fin (i.val+1),
        (h k.val : ℂ) * y (back i k)) _).trans
          (add_le_add h1 (by rw [norm_sub_rev]; exact h2))
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (by ring)
  have he := sum_le_sum (s:=univ) (fun i _ => hb i)
  rw [← mul_sum,← sum_mul,← mul_assoc] at he
  have hyt : (∑ i, ‖y i‖^2) = (p:ℝ)*‖b‖^2 := by simp [hy]
  rw [hyt]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left he hg.le]

open scoped Topology
def major (y d : Vec p) (j : ℕ) := ∑ i, (‖d i‖ + tailMass h j * bound y)^2

theorem major_lim (y d : Vec p) :
    Tendsto (major h y d) atTop (𝓝 (sq d)) := by
  have ht : Tendsto (tailMass h) atTop (𝓝 0) :=
    (tendsto_sum_nat_add (fun k => ‖h k‖)).comp (tendsto_add_atTop_nat 1)
  unfold major sq
  apply tendsto_finsetSum
  intro i _
  simpa [Real.norm_eq_abs] using
    ((ht.mul_const (bound y)).const_add ‖d i‖).pow 2

def roll [NeZero p] (i : Fin p) (v : Vec p) (N : ℕ) : Vec N :=
  fun j => v (i + (j.val : Fin p))

theorem roll_le [NeZero p] (s y : Vec p) (j : Fin N) :
    (∑ i : Fin p, (roll i s N j - sectionMap h N (roll i y N) j)^2)
    ≤ major h y (s - circ h hh p y) j.val := by
  let d := s - circ h hh p y
  let F := fun i => (‖d i‖ + tailMass h j.val * bound y)^2
  change _ ≤ ∑ i, F i
  rw [← Equiv.sum_comp (Equiv.addRight (j.val : Fin p)) F]
  apply sum_le_sum
  intro i _
  let a := i + (j.val : Fin p)
  have he (k : Fin (j.val+1)) : a - (k.val : Fin p) = i + ((back j k).val : Fin p) := by
    rw [sub_eq_iff_eq_add,add_assoc,← Nat.cast_add]
    simp only [back,Nat.sub_add_cancel (show k.val ≤ j.val by omega)]
    rfl
  have hb : ‖circ h hh p y a - sectionMap h N (roll i y N) j‖ ≤ tailMass h j.val * bound y := by
    simpa only [circ,sectionMap,LinearMap.coe_mk,AddHom.coe_mk,he,roll] using
      remainder h hh (fun k => y (a - (k : Fin p))) (bound y) (fun _ => bd y _) j.val
  have hc : ‖s a - sectionMap h N (roll i y N) j‖ ≤ ‖d a‖ + tailMass h j.val * bound y :=
    (norm_sub_le_norm_sub_add_norm_sub _ (circ h hh p y a) _).trans
      (add_le_add le_rfl hb)
  change (s a - sectionMap h N (roll i y N) j)^2 ≤ (‖d a‖ + tailMass h j.val * bound y)^2
  simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hc 2

/-- Average the prefix bound over all phase shifts, then take the Cesaro limit. -/
theorem periodic_of_prefix [NeZero p] {g : ℝ} (hg : 0 < g)
    (hp : ∀ n, Prefix h n g) : Pass (circ h hh p) g := by
  intro φ hφ s
  let y := φ ∘ s
  let d := s - circ h hh p y
  have est (n : ℕ) : (n : ℝ) * sq y ≤ g * ∑ j ∈ range n, major h y d j := by
    have h1 : (∑ i : Fin p, sq (roll i y n)) ≤
        g * ∑ i : Fin p, sq (roll i s n - sectionMap h n (roll i y n)) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => hp n φ hφ (roll i s n)
    have h2 (j : Fin n) : (∑ i, (roll i y n j)^2) = sq y :=
      Equiv.sum_comp (Equiv.addRight (j.val : Fin p)) (fun i => (y i)^2)
    simp only [sq,Pi.sub_apply] at h1
    rw [sum_comm,sum_comm (f := fun i j =>
      (roll i s n j - sectionMap h n (roll i y n) j)^2)] at h1
    simp only [h2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
    rw [← Fin.sum_univ_eq_sum_range (major h y d)]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => roll_le h hh s y j) hg.le)
  have ht := (major_lim h y d).cesaro.const_mul g
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  change sq y ≤ g * ((n:ℝ)⁻¹ * ∑ j ∈ range n, major h y d j)
  rw [mul_left_comm, le_inv_mul_iff₀ (by positivity : (0:ℝ) < n)]
  exact est n

/-- Uniform squared-gain bound on all positive periods. -/
def Uniform (hh : Summable fun k => ‖h k‖) :=
  ∃ g : ℝ, 0 < g ∧ ∀ p : ℕ, ∀ [NeZero p], Pass (circ h hh p) g

/-- It suffices to clear the explicit tail threshold at one period. -/
def Clears (hh : Summable fun k => ‖h k‖) :=
  ∃ p : ℕ, ∃ _hp : NeZero p, ∃ g : ℝ, 0 < g ∧ Pass (circ h hh p) g ∧ g * cost h p < p

theorem clears_of_uniform (hu : Uniform h hh) : Clears h hh := by
  obtain ⟨g,hg,hp⟩ := hu
  obtain ⟨p,hn,hb⟩ := long_window h (4*g)
  let : NeZero p := ⟨hn.ne'⟩
  refine ⟨p,inferInstance,g,hg,hp p,?_⟩
  unfold cost
  linarith

theorem test_of_clears (hc : Clears h hh) : Test h := by
  obtain ⟨p,hp,g,hg,ha,hb⟩ := hc
  exact finite_test h hh hg ha hb

theorem robust_iff (h0 : h 0 = 0) : Robust h ↔ Uniform h hh := by
  constructor
  · rintro ⟨g,hg,hp⟩
    exact ⟨g,hg,fun _ _ => periodic_of_prefix h hh hg hp⟩
  · exact fun hu => (convolution_iff h h0 hh).mpr (test_of_clears h hh (clears_of_uniform h hh hu))

theorem single_period_iff (h0 : h 0 = 0) : Robust h ↔ Clears h hh :=
  ⟨fun hr => clears_of_uniform h hh ((robust_iff h hh h0).mp hr),
   fun hc => (convolution_iff h h0 hh).mpr (test_of_clears h hh hc)⟩

/-- A failed uniform gain produces approximate cyclic orbits at every
period whose tail threshold is small enough. -/
theorem witness [NeZero p] (h0 : h 0 = 0) (hr : ¬ Robust h) {g : ℝ}
    (hg : 0 < g) (ht : g * cost h p < p) :
    ∃ φ, Slope φ ∧ ∃ s : Vec p, g * sq (s - circ h hh p (φ ∘ s)) < sq (φ ∘ s) := by
  by_contra! hn
  exact hr ((single_period_iff h hh h0).mpr ⟨p,inferInstance,g,hg,hn,ht⟩)

include hh in
theorem scaled (κ : ℝ) : Summable fun k => ‖(κ • h) k‖ := by
  simpa [norm_mul] using hh.mul_left ‖κ‖

theorem physical_periodic_iff {κ : ℝ} (hk : 0 < κ) (h0 : h 0 = 0) :
    Physical h κ ↔ Uniform (κ • h) (scaled h hh κ) := by
  rw [normalize h hk,robust_iff _ _ (by simp [h0])]

theorem graph_pass (g : ℝ) : Pass A g ↔
    ∀ y x : Vec N, K y x → sq y ≤ g * sq (y + x - A y) := by
  rw [pass_iff,← full_iff]
  simp only [Valid,value,sub_nonneg]

theorem eventually_small (g : ℝ) :
    ∀ᶠ n : ℕ in atTop, g * cost h n < (n : ℝ) := by
  have ht : Tendsto (tailMass h) atTop (𝓝 0) :=
    (tendsto_sum_nat_add (fun k => ‖h k‖)).comp (tendsto_add_atTop_nat 1)
  have hlim := ((ht.pow 2).cesaro).const_mul (4*g)
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : 4*g*(0:ℝ)^2 < 1)),
    eventually_gt_atTop 0] with n hn hp
  change 4*g * ((n:ℝ)⁻¹ * ∑ i ∈ range n, tailMass h i ^ 2) < 1 at hn
  rw [mul_left_comm,inv_mul_lt_iff₀ (by positivity : (0:ℝ) < n)] at hn
  unfold cost
  rw [Fin.sum_univ_eq_sum_range (fun k => tailMass h k ^ 2)]
  linarith

/-- The residual compared with output energy, without a compactness
or attainment assumption. The strict inequality forces a nonzero output. -/
def Approx (hh : Summable fun k => ‖h k‖) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ y x : Vec n,
    K y x ∧ sq (y + x - circ h hh n y) < ε * sq y

theorem not_robust_iff (h0 : h 0 = 0) : ¬ Robust h ↔ Approx h hh := by
  constructor
  · intro hn ε he
    filter_upwards [eventually_small h ε⁻¹] with n ht
    intro inst
    obtain ⟨φ,hφ,s,hs⟩ := witness h hh h0 hn (by positivity : 0 < ε⁻¹) ht
    refine ⟨φ ∘ s,fun i => s i - φ (s i),graph hφ s,?_⟩
    rw [show (φ ∘ s) + (fun i => s i - φ (s i)) = s by ext; simp]
    exact (inv_mul_lt_iff₀ he).mp hs
  · intro ha hr
    obtain ⟨g,hg,hp⟩ := (robust_iff h hh h0).mp hr
    obtain ⟨n,hn,hn'⟩ := ((ha g⁻¹ (by positivity)).and (eventually_gt_atTop 0)).exists
    let : NeZero n := ⟨hn'.ne'⟩
    obtain ⟨y,x,hk,hs⟩ := hn
    exact (not_lt.mpr ((graph_pass _ g).mp (hp n) y x hk)) ((lt_inv_mul_iff₀ hg).mp hs)

/-- Physical slope κ. Output coordinates in Approx are normalised by κ. -/
theorem physical_duality {κ : ℝ} (hk : 0 < κ) (h0 : h 0 = 0) :
    ¬ Physical h κ ↔ Approx (κ • h) (scaled h hh κ) := by
  rw [normalize h hk,not_robust_iff _ _ (by simp [h0])]

theorem exact_orbit [NeZero p] {y x : Vec p} (hk : K y x)
    (hy : 0 < sq y) (he : y + x = circ h hh p y) : ¬ Robust h := by
  rintro ⟨g,hg,hp⟩
  have ht := (graph_pass _ g).mp (periodic_of_prefix h hh hg hp) y x hk
  rw [he, sub_self,show sq (0 : Vec p) = 0 by simp [sq],mul_zero] at ht
  exact (not_le.mpr hy) ht

end DiscreteIQC.IO.Periodic
