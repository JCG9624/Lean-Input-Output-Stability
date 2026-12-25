module
public import InputOutput.DiscreteTime.WindowIQC
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Ring

/-! A real scalar convolution plant, unit slope normalisation and block order
[output y, residual x]. No state space or rationality assumption. -/
@[expose] public noncomputable section
namespace DiscreteIQC.IO
open OZF Finset Filter
open scoped Topology
variable {N : ℕ} (h : ℕ → ℝ)

def back (i : Fin N) (k : Fin (i.val+1)) : Fin N := ⟨i.val-k.val,by omega⟩

def sectionMap (N : ℕ) : Vec N →ₗ[ℝ] Vec N where
  toFun y i := ∑ k : Fin (i.val+1), h k.val * y (back i k)
  map_add' x y := by ext i; simp [mul_add,sum_add_distrib]
  map_smul' a x := by ext i; simp [mul_left_comm, mul_sum]

def sq (y : Vec N) := ∑ i, (y i)^2

def Prefix (N : ℕ) (g : ℝ) := ∀ φ, Slope φ → ∀ s : Vec N,
  sq (φ ∘ s) ≤ g * sq (s - sectionMap h N (φ ∘ s))

def Robust := ∃ g : ℝ, 0 < g ∧ ∀ N, Prefix h N g

def D (N : ℕ) : Matrix (Fin N) (Idx N) ℝ :=
  Matrix.of fun i => Sum.elim (LinearMap.toMatrix' (LinearMap.id - sectionMap h N) i)
    (fun j => if i = j then 1 else 0)

def Y (N : ℕ) : Matrix (Fin N) (Idx N) ℝ :=
  Matrix.of fun i => Sum.elim (fun j => if i = j then 1 else 0) (fun _ => 0)

def P (N : ℕ) (g : ℝ) : Block N :=
  g • ((D h N).transpose * D h N) - (Y N).transpose * Y N

theorem symm (N : ℕ) (g : ℝ) : (P h N g).transpose = P h N g := by
  simp [P,Matrix.transpose_mul]

theorem value (g : ℝ) (y x : Vec N) :
    full (P h N g) y x = g * sq (y + x - sectionMap h N y) - sq y := by
  have hd : (D h N).mulVec (Sum.elim y x) = y + x - sectionMap h N y := by
    have he := LinearMap.toMatrix'_mulVec (LinearMap.id - sectionMap h N) y
    funext i
    change (∑ j : Idx N, D h N i j * Sum.elim y x j) = _
    rw [Fintype.sum_sum_type]
    simp only [D,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
    change ((LinearMap.toMatrix' (LinearMap.id - sectionMap h N)).mulVec y i + _) = _
    rw [he]
    simp [ite_mul]; ring
  have hy : (Y N).mulVec (Sum.elim y x) = y := by
    funext i; simp [Y,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,ite_mul]
  rw [full,quad,P,Matrix.sub_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,dotProduct_sub,dotProduct_smul,Matrix.dotProduct_mulVec,
    Matrix.dotProduct_mulVec _ (Y N).transpose,Matrix.vecMul_transpose,Matrix.vecMul_transpose,hd,hy]
  simp [dotProduct,sq,pow_two]

theorem prefix_iff (N : ℕ) (g : ℝ) : Prefix h N g ↔ Certificate (P h N g) := by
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

def delays (N : ℕ) (i : Fin N) := N-1-i.val

def response (ω : Ω) := ∑' k : ℕ, (h k : ℂ) * phase ω ^ k

def partialG (ω : Ω) (j : ℕ) :=
  ∑ k : Fin (j+1), (h k.val : ℂ) * phase ω ^ k.val

def tailMass (j : ℕ) := ∑' k : ℕ, ‖h (k+(j+1))‖


theorem tail_bound (hh : Summable fun k => ‖h k‖) (ω : Ω) (j : ℕ) :
    ‖response h ω - partialG h ω j‖ ≤ tailMass h j := by
  let f := fun k : ℕ => (h k : ℂ) * phase ω ^ k
  have ne (k : ℕ) : ‖f k‖ = ‖h k‖ := by simp [f,norm_pow,phase_norm]
  have hv : Summable (fun k => ‖f k‖) := by simpa only [ne] using hh
  have hs := hv.of_norm.sum_add_tsum_nat_add (j+1)
  change ‖(∑' k, f k) - (∑ k : Fin (j+1), f k.val)‖ ≤ _
  rw [Fin.sum_univ_eq_sum_range f,← hs,add_sub_cancel_left]
  have ht := norm_tsum_le_tsum_norm (f := fun k => f (k+(j+1))) ((summable_nat_add_iff (j+1)).mpr hv)
  simpa only [ne,tailMass] using ht

theorem long_window (g : ℝ) :
    ∃ N : ℕ, 0 < N ∧ g * (∑ i : Fin N, tailMass h i.val ^ 2) < (N:ℝ)/2 := by
  have ht : Tendsto (tailMass h) atTop (𝓝 0) :=
    (tendsto_sum_nat_add (fun k => ‖h k‖)).comp (tendsto_add_atTop_nat 1)
  have hlim := ((ht.pow 2).cesaro).const_mul g
  obtain ⟨N,hN,hp⟩ := ((hlim.eventually (gt_mem_nhds
    (by norm_num : g*(0:ℝ)^2 < 1/2))).and (eventually_gt_atTop 0)).exists
  refine ⟨N,hp,?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun k => tailMass h k ^ 2)]
  change g * ((N:ℝ)⁻¹ * ∑ i ∈ range N, tailMass h i ^ 2) < 1/2 at hN
  rw [mul_left_comm,inv_mul_lt_iff₀ (by positivity : (0:ℝ) < N)] at hN
  linarith

def error (y x : Fin N → ℂ) (i : Fin N) :=
  y i + x i - ∑ k : Fin (i.val+1), (h k.val : ℂ) * y (back i k)

theorem complex_value (g : ℝ) (y x : Fin N → ℂ) :
    density (P h N g) (Sum.elim y x) =
      g * (∑ i, ‖error h y x i‖^2) - ∑ i, ‖y i‖^2 := by
  rw [density_split]
  have e (f : ℂ → ℝ) : (fun i => f (Sum.elim y x i)) = Sum.elim (f ∘ y) (f ∘ x) := by
    funext i; cases i <;> rfl
  rw [e Complex.re,e Complex.im,← full,← full,value,value]
  simp only [Complex.sq_norm,Complex.normSq_apply]
  simp only [sum_add_distrib,sq,
    Pi.sub_apply,Pi.add_apply,Function.comp_apply,sectionMap,LinearMap.coe_mk,AddHom.coe_mk,
    error,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.re_sum,
    Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,pow_two]
  ring

theorem error_eval (ω : Ω) (b : ℂ) (i : Fin N) :
    error h (fun j => phase ω ^ delays N j * b)
      (fun j => phase ω ^ delays N j * (response h ω * b - b)) i =
        phase ω ^ delays N i * ((response h ω - partialG h ω i.val)*b) := by
  have he (k : Fin (i.val+1)) :
      (h k.val : ℂ) * (phase ω ^ delays N (back i k) * b) =
        phase ω ^ delays N i * (((h k.val : ℂ) * phase ω ^ k.val)*b) := by
    rw [show delays N (back i k) = delays N i + k.val by unfold delays back; simp; omega,pow_add]
    ring
  simp only [error,he,← mul_sum,← sum_mul,partialG]
  ring

def H : Response := fun ω => response h ω • ContinuousLinearMap.id ℂ ℂ

theorem fdi (hh : Summable fun k => ‖h k‖) {g : ℝ} (hg : 0 < g)
    (hn : g * (∑ i : Fin N, tailMass h i.val ^ 2) ≤ (N:ℝ)/2) (ω : Ω) (b : ℂ) :
    density (P h N g) (freqWindow (delays N) ω (H h ω b) b) ≤ -((N:ℝ)/2)*‖b‖^2 := by
  let y := fun i : Fin N => phase ω ^ delays N i * b
  let x := fun i : Fin N => phase ω ^ delays N i * (response h ω * b - b)
  change density _ (Sum.elim y x) ≤ _
  rw [complex_value]
  have ht (i : Fin N) : ‖error h y x i‖^2 ≤ tailMass h i.val ^ 2 * ‖b‖^2 := by
    unfold y x
    rw [error_eval,norm_mul,norm_pow,phase_norm,one_pow,one_mul,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (tail_bound h hh ω i.val) 2) (sq_nonneg _)
  have he := sum_le_sum (s:=univ) (fun i _ => ht i)
  rw [← sum_mul] at he
  have hy : (∑ i, ‖y i‖^2) = (N:ℝ)*‖b‖^2 := by simp [y,norm_pow,phase_norm]
  rw [hy]
  linarith only [mul_le_mul_of_nonneg_left he hg.le,mul_le_mul_of_nonneg_right hn (sq_nonneg ‖b‖)]

theorem necessity (hh : Summable fun k => ‖h k‖) (hr : Robust h) :
    ∃ N : ℕ, 0 < N ∧ ∃ M : Block N, M.transpose = M ∧ Certificate M ∧
      ∀ ω b, density M (freqWindow (delays N) ω (H h ω b) b) ≤ -((N:ℝ)/2)*‖b‖^2 := by
  obtain ⟨g,hg,hp⟩ := hr
  obtain ⟨N,hN,ht⟩ := long_window h g
  exact ⟨N,hN,P h N g,symm h N g,(prefix_iff h N g).mp (hp N),fdi h hh hg ht.le⟩

theorem frequency_converse (hh : Summable fun k => ‖h k‖) (hr : Robust h) :
    ∃ N : ℕ, 0 < N ∧ ∃ M : Block N, M.transpose = M ∧ Certificate M ∧
      ∃ ε : ℝ, 0 < ε ∧ StrictFDI (delays N) M (H h) ε := by
  obtain ⟨N,hN,M,hm,hc,hf⟩ := necessity h hh hr
  exact ⟨N,hN,M,hm,hc,N/2,by positivity,Eventually.of_forall hf⟩

open MeasureTheory
variable {G : Signal ℝ →ₗ[ℝ] Signal ℝ} {a ε : ℝ}

/-- The operator and finite Toeplitz matrices describe the same convolution. -/
def Sections (G : Signal ℝ →ₗ[ℝ] Signal ℝ) :=
  ∀ N (y : Signal ℝ) (i : Fin N), G y i.val = sectionMap h N (fun j => y j.val) i

def uniformK (a ε : ℝ) (B : Form S S) :=
  let g := max 1 (Real.sqrt a)
  (1 + g * max 1 (‖B‖ * (2*g+1) / ε))^2

theorem common_estimate (hg : GainSq G a) {φ : ℝ → ℝ} (hp : Slope φ)
    (B : Form S S) (he : 0 < ε)
    (iqc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v, 0 ≤ Q B v (t • (gain hp).restrict₂ v))
    (strict : ∀ w, Q B (hg.restrict₂ w) w ≤ -ε * ‖w‖^2) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Estimate (energy ℝ) (DiscreteIQC.residual (G ∘ memory φ) t) (uniformK a ε B * ·) := by
  let g := max 1 (Real.sqrt a)
  let c := 1 + g * max 1 (‖B‖ * (2*g+1) / ε)
  intro t ht ht' x hx b hb
  let v : S := ⟨x, (finite_iff_mem _).mp hx⟩
  let w := t • (gain hp).restrict₂ v
  let u := hg.restrict₂ w
  have sep : ‖v‖ ≤ c * ‖v-u‖ := quadratic_separator B
    (le_max_left 1 (Real.sqrt a)) he v u w (hg.norm_bound w) (iqc t ht ht' v) (strict w)
  have diff : (⇑(v-u) : Signal ℝ) = DiscreteIQC.residual (G ∘ memory φ) t x := by
    change x - G (t • memory φ x) = _
    rw [map_smul]
    rfl
  have hr : ‖v-u‖^2 ≤ b := (bounded_iff_norm _ _).mp (by rw [diff]; exact hb)
  apply (bounded_iff_norm v _).mpr
  have hs := pow_le_pow_left₀ (norm_nonneg _) sep 2
  rw [mul_pow] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hr (sq_nonneg _))

theorem en_vec (v : Signal ℝ) (N : ℕ) :
    en (energy ℝ) v N = sq (fun i : Fin N => v i.val) := by
  rw [en_eq_sum,sq,Fin.sum_univ_eq_sum_range (fun i => (v i)^2)]
  simp [Real.norm_eq_abs]

def Test := ∃ N : ℕ, 0 < N ∧ ∃ M : Block N, M.transpose = M ∧ Certificate M ∧
      ∃ ε : ℝ, 0 < ε ∧ StrictFDI (delays N) M (H h) ε

theorem io_iff (hh : Summable fun k => ‖h k‖)
    (hg : GainSq G a) (sec : Sections h G)
    (rep : Represents Complex.ofRealLI Complex.ofRealLI hg (H h))
    (wp : ∀ φ, Slope φ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      WellPosed (DiscreteIQC.residual (G ∘ memory φ) t)) :
    Robust h ↔ Test h := by
  refine ⟨frequency_converse h hh,?_⟩
  rintro ⟨n,_,M,_,hc,ε,he,hf⟩
  let d := delays n
  let B := blockForm d M
  have strict : ∀ w : S, Q B (hg.restrict₂ w) w ≤ -ε * ‖w‖^2 := by
    intro w
    unfold B
    rw [parseval_block,← DiscreteIQC.parseval Complex.ofRealLI w,← integral_const_mul]
    have hi : Integrable (fun ω => ‖FT w ω‖^2) μ :=
      MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp (FT w)) (by decide)
    apply integral_mono_ae (integrable _ _ _) (hi.const_mul _)
    filter_upwards [spectrum_ae d (hg.restrict₂ w) w,rep w,hf] with ω hs hr hf'
    change FT (hg.restrict₂ w) ω = H h ω (FT w ω) at hr
    rw [hs,hr]
    exact hf' _
  let K := uniformK a ε B
  have hk : 0 ≤ K := sq_nonneg _
  refine ⟨K+1,by positivity,?_⟩
  intro N φ hp s
  have est := common_estimate hg hp B he (fun _ ht ht' => soft d hc hp ht ht') strict
  have sol := endpoint _ (hg.comp (gain hp)) hk (wp φ hp) est
  let v : Signal ℝ := fun j => if hj : j < N then s ⟨j,hj⟩ else 0
  let u := DiscreteIQC.residual (G ∘ memory φ) 1 v
  have hv (i : Fin N) : v i.val = s i := by simp [v]
  have hy : (fun i : Fin N => memory φ v i.val) = φ ∘ s := by
    funext i; simp [memory,hv]
  have hu : (fun i : Fin N => u i.val) = s - sectionMap h N (φ ∘ s) := by
    funext i
    change v i.val - 1 • G (memory φ v) i.val = _
    rw [hv,one_smul,sec N _ i,hy]
    rfl
  have ht := sol.2 u N
  rw [show (wp φ hp 1 zero_le_one le_rfl).solve u = v from
    (wp φ hp 1 zero_le_one le_rfl).left v] at ht
  have hy' := (gain hp).2 v N
  rw [one_mul] at hy'
  have hb := hy'.trans (ht.trans (mul_le_mul_of_nonneg_right
    (by linarith : K ≤ K+1) (en_nonneg u N)))
  rw [en_vec,en_vec,hy,hu] at hb
  exact hb


def coeff (k : ℕ) : ℝ →L[ℝ] ℝ := h k • ContinuousLinearMap.id ℝ ℝ

def conv : Signal ℝ →ₗ[ℝ] Signal ℝ where
  toFun x n := fir (range (n+1)) (coeff h) x n
  map_add' _ _ := by funext n; simp
  map_smul' _ _ := by funext n; simp

theorem conv_eval (x : Signal ℝ) (n : ℕ) :
    conv h x n = ∑ i ∈ range (n+1), h i * x (n-i) := by
  change fir _ _ _ _ = _
  rw [fir_apply]
  apply sum_congr rfl
  intro i hi
  rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
  rfl

theorem sections : Sections h (conv h) := by
  intro N y i
  rw [conv_eval,← Fin.sum_univ_eq_sum_range (fun k => h k * y (i.val-k))]
  rfl

theorem conv_gain (hh : Summable fun k => ‖h k‖) :
    GainSq (conv h) ((∑' k, ‖h k‖)^2) := by
  refine ⟨sq_nonneg _, fun x N => ?_⟩
  have he : en (energy ℝ) (conv h x) N =
      en (energy ℝ) (fir (range N) (coeff h) x) N := by
    rw [en_eq_sum,en_eq_sum]
    apply sum_congr rfl
    intro n hn
    congr 2
    change fir (range (n+1)) (coeff h) x n = _
    rw [fir_apply,fir_apply]
    apply sum_subset (range_mono (mem_range.mp hn))
    intro i _ hi
    exact ite_eq_right (fun h => hi (mem_range.mpr (Nat.lt_succ_of_le h)))
  rw [he]
  refine ((fir_gain (range N) (coeff h)).2 x N).trans ?_
  apply mul_le_mul_of_nonneg_right _ (en_nonneg _ _)
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
  simpa [coeff,norm_smul] using hh.sum_le_tsum (range N) (fun _ _ => norm_nonneg _)

theorem conv_rep (hh : Summable fun k => ‖h k‖) :
    Represents Complex.ofRealLI Complex.ofRealLI (conv_gain h hh) (H h) := by
  intro x
  let z := fun m => h m • (shift_gain ℝ m).restrict₂ x
  have hz : Summable z := by
    apply Summable.of_norm
    simpa only [z,norm_smul,shift_norm] using hh.mul_right ‖x‖
  have eq : (conv_gain h hh).restrict₂ x = ∑' m, z m := by
    apply lp.ext
    funext n
    change conv h x n = (∑' m, z m) n
    rw [conv_eval]
    have hv := hz.hasSum.mapL (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n)
    change HasSum (fun i => z i n) ((∑' m, z m) n) at hv
    rw [← hv.tsum_eq,tsum_eq_sum (s:=range (n+1))]
    · apply sum_congr rfl
      intro i hi
      change _ = h i * shift ℝ i x n
      rw [shift_apply,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
    · intro i hi
      change h i * shift ℝ i x n = _
      rw [shift_apply,ite_eq_right (by simp at hi; omega),mul_zero]
  rw [eq]
  have ht := (FT.continuous.tendsto _).comp hz.hasSum.tendsto_sum_nat
  obtain ⟨r,hr,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have he (m : ℕ) : ∀ᵐ ω ∂μ, FT (z m) ω = (h m : ℂ) * phase ω ^ m * FT x ω := by
    unfold z
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (h m) (FT ((shift_gain ℝ m).restrict₂ x)),
      dtft_shift Complex.ofRealLI m x] with ω h₁ h₂
    change FT _ ω = _ at h₂
    rw [h₁,Pi.smul_apply,h₂,Complex.real_smul,smul_eq_mul,mul_assoc]
  filter_upwards [ha,ae_all_iff.mpr he,ae_all_iff.mpr
    (fun N => Lp.coeFn_finsetSum (range N) (fun m => FT (z m)))] with ω hw ha' hs
  have hf : Summable (fun k => (h k : ℂ)*phase ω ^ k) := by
    apply Summable.of_norm
    simpa [norm_pow,phase_norm] using hh
  apply tendsto_nhds_unique hw
  apply ((hf.hasSum.mul_right (FT x ω)).tendsto_sum_nat.comp hr.tendsto_atTop).congr
  intro i
  change _ = FT (∑ k ∈ range (r i), z k) ω
  rw [map_sum,hs,Finset.sum_apply]
  exact sum_congr rfl fun k _ => (ha' k).symm

theorem past (h0 : h 0 = 0) (φ : ℝ → ℝ) (n : ℕ) (x y : Signal ℝ)
    (he : ∀ i, i < n → x i = y i) :
    conv h (memory φ x) n = conv h (memory φ y) n := by
  rw [conv_eval,conv_eval]
  apply sum_congr rfl
  intro i hi
  by_cases hz : i = 0
  · simp [hz,h0]
  · have hi' := mem_range.mp hi
    simp only [memory,Function.comp_apply,he (n-i) (by omega)]

def solve (φ : ℝ → ℝ) (t : ℝ) (d : Signal ℝ) : Signal ℝ :=
  WellFounded.fix (C:=fun _ => ℝ) Nat.lt_wfRel.wf fun n rec =>
    d n + t * conv h (memory φ (fun i => if hi : i < n then rec i hi else 0)) n

theorem solve_eq (h0 : h 0 = 0) (φ : ℝ → ℝ) (t : ℝ) (d : Signal ℝ) (n : ℕ) :
    solve h φ t d n = d n + t * conv h (memory φ (solve h φ t d)) n := by
  unfold solve
  rw [WellFounded.fix_eq]
  congr 2
  apply past h h0
  intro i hi
  simp [hi]

def wellposed (h0 : h 0 = 0) (φ : ℝ → ℝ) (t : ℝ) :
    WellPosed (DiscreteIQC.residual (conv h ∘ memory φ) t) where
  solve := solve h φ t
  left x := by
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [solve_eq h h0, past h h0 φ n _ x ih]
      simp [DiscreteIQC.residual]
  right d := by
    funext n
    change solve h φ t d n - t * conv h (memory φ (solve h φ t d)) n = _
    rw [solve_eq h h0,add_sub_cancel_right]
  causal := by
    intro N d
    have he (n : ℕ) (hn : n < N) : solve h φ t (cut N d) n = solve h φ t d n := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rw [solve_eq h h0,solve_eq h h0 φ t d,
          past h h0 φ n _ (solve h φ t d) (fun i hi => ih i hi (by omega))]
        simp [cut,hn]
    funext n
    by_cases hn : n < N
    · simp only [cut,ite_eq_left hn]; exact he n hn
    · simp [cut,hn]

/-- Full equivalence for strictly proper, absolutely summable real convolution.
No assumption on a realisation, gain bound or feedback inverse. -/
theorem convolution_iff (h0 : h 0 = 0) (hh : Summable fun k => ‖h k‖) :
    Robust h ↔ Test h :=
  io_iff h hh (conv_gain h hh) (sections h) (conv_rep h hh)
    (fun φ _ t _ _ => wellposed h h0 φ t)


/-- Original output and slope bound κ. -/
def Physical (κ : ℝ) := ∃ g : ℝ, 0 < g ∧ ∀ N : ℕ, ∀ φ : ℝ → ℝ,
    Slope (fun s => φ s / κ) → ∀ s : Vec N,
    sq (φ ∘ s) ≤ g * sq (s - sectionMap h N (φ ∘ s))

theorem scale_section (κ : ℝ) (y : Vec N) :
    sectionMap h N (κ • y) = sectionMap (κ • h) N y := by
  ext i
  simp [sectionMap,mul_assoc,mul_sum]

theorem scale_sq (κ : ℝ) (y : Vec N) : sq (κ • y) = κ^2 * sq y := by
  simp [sq,mul_pow,mul_sum]

theorem normalize {κ : ℝ} (hk : 0 < κ) : Physical h κ ↔ Robust (κ • h) := by
  constructor
  · rintro ⟨g,hg,hp⟩
    refine ⟨g/κ^2,by positivity,?_⟩
    intro N ψ hψ s
    have he : (fun a => (κ • ψ) a / κ) = ψ := by
      ext a; simp [mul_div_cancel_left₀ _ hk.ne']
    have ht := hp N (κ • ψ) (by rw [he]; exact hψ) s
    rw [show (κ • ψ) ∘ s = κ • (ψ ∘ s) from rfl,scale_sq,scale_section] at ht
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact ht
  · rintro ⟨g,hg,hp⟩
    refine ⟨κ^2*g,by positivity,?_⟩
    intro N φ hφ s
    let ψ := fun a => φ a / κ
    have he : φ ∘ s = κ • (ψ ∘ s) := by
      ext i; exact (mul_div_cancel₀ _ hk.ne').symm
    rw [he,scale_sq,scale_section,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hp N ψ hφ s) (sq_nonneg _)

theorem physical_iff {κ : ℝ} (hk : 0 < κ) (h0 : h 0 = 0)
    (hh : Summable fun k => ‖h k‖) : Physical h κ ↔ Test (κ • h) := by
  rw [normalize h hk]
  apply convolution_iff
  · simp [h0]
  · simpa [norm_mul] using hh.mul_left ‖κ‖


theorem boundary_identity (g : ℝ) (ω : Ω) (b : ℂ) :
    density (P h N g) (freqWindow (delays N) ω (H h ω b) b) =
      (g * (∑ i : Fin N, ‖response h ω - partialG h ω i.val‖^2) - (N:ℝ))*‖b‖^2 := by
  change density _ (Sum.elim (fun j => phase ω ^ delays N j * b)
    (fun j => phase ω ^ delays N j * (response h ω * b - b))) = _
  rw [complex_value]
  simp only [error_eval,norm_mul,norm_pow,phase_norm,one_pow,one_mul,mul_pow,
    ← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end DiscreteIQC.IO
