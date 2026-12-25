module
public import InputOutput.DiscreteTime.RecoveryBase
import Mathlib.Tactic.Ring

/-! Finite spectral measures and graph factors, in unit-slope coordinates. -/
@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology
variable {h : Sig} {N : ℕ}

/-- Moment equality in trace-pairing form, for every real matrix.
Weights of graph factors are absorbed in their sizes. -/
structure Dual (h : Sig) (N : ℕ) where
  atoms : ℕ
  y : Fin atoms → Vec N
  x : Fin atoms → Vec N
  graph : ∀ j, K (y j) (x j)
  bands : ℕ
  freq : Fin bands → Ω
  weight : Fin bands → ℝ
  pos : ∀ j, 0 ≤ weight j
  prob : ∑ j, weight j = 1
  moment : ∀ M : Block N,
    (∑ j, full M (y j) (x j)) =
      ∑ k, weight k * density M (freqWindow (delays N) (freq k)
        (H h (freq k) 1) 1)

def UnboundedDual (h : Sig) := ∀ m : ℕ, ∃ N ≥ m, Nonempty (Dual h N)
def pad (y : Vec N) : Sig := fun i => if hi : i < N then y ⟨i,hi⟩ else 0

theorem padEnd (v : Vec N) : Ends (pad v) N :=
  fun _ hi => dite_eq_right (not_lt.mpr hi)

theorem padAt (v : Vec N) (i : Fin N) : pad v i.val = v i := by simp [pad]

theorem padOrd {y x : Vec N} (g : K y x) : Ordered (pad y) (pad x) := by
  let idx := fun i : ℕ => if hi : i < N then (⟨i,hi⟩ : Fin N).succ else 0
  have e (v : Vec N) (i : ℕ) : pad v i = anchor v (idx i) := by
    by_cases hi : i < N
    · simp only [pad,idx,dite_eq_left hi,anchor_succ]
    simp [pad,idx,hi]
  intro i j
  unfold Compat
  rw [e,e,e,e]
  exact g _ _

theorem Dual.mass (d : Dual h N) (i : Fin N) :
    ∑ j, (d.y j i)^2 = 1 := by
  let M : Block N := Matrix.of fun u v =>
    if u = Sum.inl i then (if v = Sum.inl i then (1:ℝ) else 0) else 0
  have re (y x : Vec N) : full M y x = (y i)^2 := by
    simp [full,quad_sum,M,ite_mul,pow_two]
  have ce (w : Ω) : density M (freqWindow (delays N) w (H h w 1) 1) = 1 := by
    simp [density,M,ite_mul,freqWindow]
    rw [← Complex.normSq_apply,← Complex.sq_norm,norm_pow,phase_norm,one_pow,one_pow]
  simpa only [re,ce,mul_one,d.prob] using d.moment M

theorem Dual.energy_sum (d : Dual h N) {m : ℕ} (hm : m ≤ N) :
    ∑ j, E (pad (d.y j)) m = (m : ℝ) := by
  simp only [esq]
  rw [sum_comm]
  have e (i : ℕ) (hi : i ∈ range m) :
      ∑ j, pad (d.y j) i ^ 2 = 1 := by
    have hl := (mem_range.mp hi).trans_le hm
    simpa [pad,hl] using d.mass ⟨i,hl⟩
  rw [sum_congr rfl e]
  simp

theorem Dual.prefix (d : Dual h N) (hh : Summable fun k => ‖h k‖) {g : ℝ} (hg : 0 < g)
    (hn : g * (∑ i : Fin N, tailMass h i.val ^ 2) ≤ (N:ℝ)/2) :
    g * (∑ j, E (res h (pad (d.y j)) (pad (d.x j))) N) ≤ (N:ℝ)/2 := by
  have re (y x : Vec N) : full (P h N g) y x =
      g * E (res h (pad y) (pad x)) N - E (pad y) N := by
    unfold E
    rw [value,en_vec,en_vec]
    have a : (fun i : Fin N => pad y i.val) = y := funext (padAt y)
    have b : (fun i : Fin N => res h (pad y) (pad x) i.val) =
        y+x-sectionMap h N y := by
      ext i
      simp only [res,Pi.sub_apply,Pi.add_apply,padAt,sections h N (pad y) i]
    rw [a,b]
  have he := d.moment (P h N g)
  simp only [re,sum_sub_distrib,← mul_sum,d.energy_sum (le_refl N)] at he
  have hb := sum_le_sum (s:=univ) (fun k _ => mul_le_mul_of_nonneg_left
    (fdi h hh hg hn (d.freq k) 1) (d.pos k))
  rw [← sum_mul,d.prob,norm_one] at hb
  linarith

def tail (h : Sig) (m : ℕ) : Sig := fun k => if k < m then 0 else h k

theorem tailGain (hh : Summable fun k => ‖h k‖) (m : ℕ) :
    GainSq (conv (tail h m)) ((∑' k, ‖h (k+m)‖)^2) := by
  have h1 : Summable fun k => ‖tail h m k‖ := by
    apply (summable_nat_add_iff m).mp
    simpa [tail] using (summable_nat_add_iff m).mpr hh
  have eq := h1.sum_add_tsum_nat_add m
  rw [sum_eq_zero (fun i hi => by simp [tail,mem_range.mp hi]),zero_add] at eq
  have hg := conv_gain _ h1
  rw [← eq] at hg
  simpa [tail] using hg

theorem full_cost (hh : Summable fun k => ‖h k‖) (y x : Sig) (hy : Ends y N)
    (hx : Ends x N) (m T : ℕ) :
    E (res h y x) T ≤ E (res h y x) N +
       2*(∑' k, ‖h (k+m)‖)^2 * E y N +
       2*(∑' k, ‖h k‖)^2 * (E y N - E y (N-m)) := by
  let u := cut (N-m) y
  let v := y-u
  have eu : E u T ≤ E y N := by
    rw [show E u T = E y (min T (N-m)) from en_cut _ _ _ _]
    exact eend hy _
  have ev : E v T ≤ E y N - E y (N-m) := by
    have he : Ends v N := fun i hi => by simp [v,u,cut,hy i hi,show ¬ i < N-m by omega]
    have eq := epart (u:=v) (v:=y) (Nat.sub_le N m)
      (fun i hi _ => by simp [v,u,cut,not_lt.mpr hi])
    have ez : E v (N-m) = 0 := by
      rw [esq]; exact sum_eq_zero fun i hi => by simp [v,u,cut,mem_range.mp hi]
    linarith [eend he T]
  have ha := ((tailGain hh m).2 u T).trans
    (mul_le_mul_of_nonneg_left eu (sq_nonneg _))
  have hb := ((conv_gain h hh).2 v T).trans
    (mul_le_mul_of_nonneg_left ev (sq_nonneg _))
  rcases le_total T N with ht|ht
  · linarith [en_mono (energy ℝ) (res h y x) ht,enn (conv (tail h m) u) T,enn (conv h v) T]
  let f := conv (tail h m) u + conv h v
  have eq := epart (u:=res h y x) (v:=-f) ht (by
    intro i hi _
    have e : conv h u i = conv (tail h m) u i := by
      rw [conv_eval,conv_eval]
      apply sum_congr rfl
      intro j _
      by_cases hj : j < m
      · simp [tail,hj,u,cut,show ¬ i-j < N-m by omega]
      simp [tail,hj]
    simp [res,hy i hi,hx i hi,f,v,map_sub,← e])
  have ee (n : ℕ) : E (-f) n = E f n := by simp [esq]
  rw [ee,ee] at eq
  have ef : E f T ≤ _ := eadd (conv (tail h m) u) (conv h v) T
  linarith [enn f N]

/-- The extracted factor has small *whole-signal* residual, including ring-down. -/
theorem extract (hh : Summable fun k => ‖h k‖) (hd : UnboundedDual h) : Packets h := by
  intro ε he
  let g := 2/ε
  have hg : 0 < g := by unfold g; positivity
  have ht := (tendsto_sum_nat_add (fun i => ‖h i‖)).pow 2
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ)^2 < ε/8 by norm_num; positivity))).exists
  change (∑' k, ‖h (k+m)‖)^2 < ε/8 at hm
  let A := (∑' k, ‖h k‖)^2
  obtain ⟨k,hk⟩ := exists_nat_gt (4*A*m/ε)
  have ht' : Tendsto (tailMass h) atTop (𝓝 0) :=
    (tendsto_sum_nat_add (fun i => ‖h i‖)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨r,hr⟩ := eventually_atTop.1 ((((ht'.pow 2).cesaro).const_mul g).eventually
    (gt_mem_nhds (by norm_num : g*(0:ℝ)^2 < 1/2)))
  obtain ⟨n,hn,⟨d⟩⟩ := hd (r+k+m+1)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpre := hr n (by omega)
  change g * ((n:ℝ)⁻¹ * ∑ i ∈ range n, tailMass h i ^ 2) < 1/2 at hpre
  rw [mul_left_comm,inv_mul_lt_iff₀ hn0] at hpre
  have hsum := d.prefix hh hg (by
    rw [Fin.sum_univ_eq_sum_range (fun i => tailMass h i ^ 2)]
    linarith)
  let Y := fun j => pad (d.y j)
  let X := fun j => pad (d.x j)
  have hb : (∑ j, E (res h (Y j) (X j)) n) ≤ ε*n/4 := by
    unfold g at hsum
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at hsum
    unfold Y X; linarith
  have eq : (∑ j, E (Y j) n) = (n:ℝ) := d.energy_sum le_rfl
  have eq' : (∑ j, E (Y j) (n-m)) = (n:ℝ)-m := by
    rw [← Nat.cast_sub (by omega : m ≤ n)]
    exact d.energy_sum (Nat.sub_le _ _)
  have hsmall : 4*A*m < (n:ℝ)*ε :=
    (div_lt_iff₀ he).mp (hk.trans_le (by exact_mod_cast (show k ≤ n by omega)))
  let cost := fun j => E (res h (Y j) (X j)) n +
    2*(∑' i, ‖h (i+m)‖)^2 * E (Y j) n + 2*A*(E (Y j) n-E (Y j) (n-m))
  have lt : (∑ j, cost j) < ∑ j, ε * E (Y j) n := by
    simp only [cost,sum_add_distrib,← mul_sum,sum_sub_distrib,eq,eq']
    linarith only [hb,hsmall,mul_lt_mul_of_pos_right hm hn0]
  obtain ⟨j,_,hj⟩ := exists_lt_of_sum_lt lt
  have hl (T) : E (res h (Y j) (X j)) T < ε * E (Y j) n :=
    (full_cost hh _ _ (padEnd _) (padEnd _) m T).trans_lt hj
  exact ⟨n,Y j,X j,padEnd _,padEnd _,padOrd (d.graph j),
    pos_of_mul_pos_right ((enn _ _).trans_lt (hl 0)) he.le,fun T => (hl T).le⟩

end DiscreteIQC.IO.Recovery
