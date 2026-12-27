import InputOutput.DiscreteTime.Schur
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-! Positive definiteness of the finite-history minimisation in Converse.
The lifted state consists of the plant state and two n-sample queues. -/
noncomputable section
namespace DiscreteIQC.Converse
open OZF Finset
set_option maxHeartbeats 1800000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : Plant E} {n : ℕ} {d L g : ℝ}

theorem sq_vanish (x : Vec n) (h : sq x = 0) : x = 0 := by
  funext i
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (x j))).mp h i (mem_univ _))

theorem history_zero (hs : Stable G d L) (hg : 0 < g)
    (p : Fin (n+1) → E) (x y : Vec n) (h : cost G d L g p x y = 0) :
    (p (Fin.last n),x,y) = (0 : State E n) := by
  have hd := hs.1
  have hl := hs.2.1
  have ha : 0 < α d g * d := by unfold α; positivity
  have hr : 0 < R d L g := by unfold R α; positivity
  have hu (i : Fin n) : 0 ≤ ((i.val:ℝ)+1)*err G p x y i :=
    mul_nonneg (by positivity) (err_nn G p x y i)
  have hw (i : Fin n) : 0 < (n:ℝ)-i.val := sub_pos.mpr (by exact_mod_cast i.isLt)
  have he : 0 ≤ up (err G p x y) := sum_nonneg fun i _ => hu i
  have hy : 0 ≤ down (fun i => (y i)^2) :=
    sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  have h1 := mul_nonneg ha.le (sq_nonneg ‖p 0‖)
  have h2 := mul_nonneg hr.le he
  unfold cost at h
  have z1 : ‖p 0‖^2 = 0 := (mul_eq_zero.mp
    (show α d g*d*‖p 0‖^2 = 0 by linarith only [h,h1,h2,hy])).resolve_left ha.ne'
  have z2 : up (err G p x y) = 0 := (mul_eq_zero.mp
    (show R d L g * up (err G p x y) = 0 by linarith only [h,h1,h2,hy])).resolve_left hr.ne'
  have z3 : down (fun i => (y i)^2) = 0 := by linarith only [h,h1,h2,hy]
  have ey : y = 0 := by
    funext i
    have t := (sum_eq_zero_iff_of_nonneg (s:=univ)
      (fun j _ => mul_nonneg (hw j).le (sq_nonneg (y j)))).mp z3 i (mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp t).resolve_left (hw i).ne')
  have ee : ∑ i, err G p x y i = 0 := by
    apply sum_eq_zero
    intro i hi
    have t := (sum_eq_zero_iff_of_nonneg (fun j _ => hu j)).mp z2 i hi
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  obtain ⟨ε,hε,b⟩ := strict_bound (n:=n) hs
  have t := b p x y 0
  rw [ee,z1,ey,show sq (0 : Vec n) = 0 by simp [sq]] at t
  have u := nonpos_of_mul_nonpos_right (show
    ε * (‖p (Fin.last n)‖^2 + sq x + 0 + (0:ℝ)^2) ≤ 0 by linarith) hε
  have sx : 0 ≤ sq x := sum_nonneg fun _ _ => sq_nonneg _
  have ex := sq_vanish x (by linarith [sq_nonneg ‖p (Fin.last n)‖])
  have ep : p (Fin.last n) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖p (Fin.last n)‖]))
  rw [ex,ey,ep]
  rfl

def StrictStorage (G : Plant E) (M : Block (n+1)) :=
  ∃ V : QuadraticForm ℝ (State E n), (∀ s, s ≠ 0 → 0 < V s) ∧
    ∀ (a : E) (x y : Vec n) (u : ℝ), (a,x,y) ≠ (0 : State E n) ∨ u ≠ 0 →
      let X := append x (out G a u)
      let Y' := append y u
      V (nextState G a u,Fin.tail X,Fin.tail Y') - V (a,x,y) + full M X Y' < 0

theorem strict_build [FiniteDimensional ℝ E] (hs : Stable G d L) (hg : 0 < g)
    (hn : 2*α d g*L ≤ (n:ℝ)+1) : StrictStorage G (P G n g) := by
  obtain ⟨V,hv,he,hb⟩ := storage hs n hg
  obtain ⟨ε,hε,hstrict⟩ := strict_bound (n:=n) hs
  refine ⟨V,?_,?_⟩
  · intro s ne
    obtain ⟨p,hp,hc⟩ := he s
    apply lt_of_le_of_ne (hv s)
    intro zero
    have z := history_zero hs hg p s.2.1 s.2.2 (hc.symm.trans zero.symm)
    rw [hp] at z
    exact ne z
  intro a x y u nonzero X Y'
  let w : ℝ := 0
  obtain ⟨p,hp,hc⟩ := he (a,x,y)
  change p (Fin.last n) = a at hp
  change V (a,x,y) = cost G d L g p x y at hc
  let z : Fin (n+2) → E := Fin.snoc p (nextState G a u)
  have hz : Fin.init z = p := Fin.init_snoc _ _
  have hx : Fin.init X = x := Fin.init_snoc _ _
  have hy : Fin.init Y' = y := Fin.init_snoc _ _
  have hlst : Fin.tail z (Fin.last n) = nextState G a u := by
    change z (Fin.last (n+1)) = _
    simp [z]
  have hlast : err G z X Y' (Fin.last n) = w^2 := by
    change ‖Fin.tail z (Fin.last n) - nextState G (Fin.init z (Fin.last n)) (Y' (Fin.last n))‖^2 +
      (X (Fin.last n) - out G (Fin.init z (Fin.last n)) (Y' (Fin.last n)))^2 = _
    rw [hlst,hz,hp]
    simp [X,Y',append,w]
  have hsum : (∑ i : Fin n, err G z X Y' i.castSucc) = ∑ i, err G p x y i := by
    change (∑ i, err G (Fin.init z) (Fin.init X) (Fin.init Y') i) = _
    rw [hz,hx,hy]
  have hsq : sq Y' = sq y + u^2 := by
    simp [sq,Y',append,Fin.sum_univ_castSucc]
  have hzero : z 0 = p 0 := congrFun hz 0
  have h := dissipation hs hg hn z X Y'
  rw [hz,hx,hy,hlast,hsum,hsq,hzero] at h
  have ht := hb (Fin.tail z) (Fin.tail X) (Fin.tail Y')
  rw [hlst] at ht
  have hq := hstrict p x y u
  rw [hp] at hq
  have total : 0 < ‖a‖^2 + sq x + sq y + u^2 := by
    have b : 0 ≤ sq x := sum_nonneg fun _ _ => sq_nonneg _
    have c : 0 ≤ sq y := sum_nonneg fun _ _ => sq_nonneg _
    have e := sq_nonneg ‖a‖
    have f := sq_nonneg u
    by_contra! bad
    have za : a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have zx := sq_vanish x (by linarith)
    have zy := sq_vanish y (by linarith)
    have zu : u = 0 := sq_eq_zero_iff.mp (by linarith)
    rcases nonzero with t|t
    · exact t (by rw [za,zx,zy];rfl)
    exact t zu
  simp only [w,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  linarith only [hc,ht,h,hq,mul_pos hε total]

theorem adapted [FiniteDimensional ℝ E] (G : Plant E) (hs : Schur G) :
    ∃ m : ℕ, ∃ d L, Stable (changeBasis G (liftState G m)) d L := by
  obtain ⟨m,c,hc,ha⟩ := power_of_schur G hs
  let T := liftState G m
  let K := ‖T.toLinearMap.toContinuousLinearMap‖^2 + 1
  have hk : 0 < K := by unfold K; positivity
  let a := (1-c)/K
  have hpos : 0 < a := div_pos (by linarith) hk
  have h : ∀ z, ‖(changeBasis G T).A z‖^2 ≤ (1-a)*‖z‖^2 := by
    intro z
    obtain ⟨x,rfl⟩ := T.surjective z
    simp only [changeBasis,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    have ht : ‖T x‖^2 ≤ K * ‖x‖^2 := by
      have he := pow_le_pow_left₀ (norm_nonneg _) (T.toLinearMap.toContinuousLinearMap.le_opNorm x) 2
      rw [mul_pow] at he
      unfold K
      exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    have he := mul_le_mul_of_nonneg_left ht hpos.le
    rw [← mul_assoc,show a*K = 1-c from div_mul_cancel₀ _ hk.ne'] at he
    have hs : ‖T (G.A x)‖^2 - ‖T x‖^2 = _ := shift_sq G m x
    linarith only [hs,ha x,he]
  exact ⟨m,stable_of_contraction (by linarith : 1-a < 1) h⟩

theorem strict_pull {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (T : E ≃ₗ[ℝ] U) {M : Block (n+1)}
    (h : StrictStorage (changeBasis G T) M) : StrictStorage G M := by
  obtain ⟨V,hv,b⟩ := h
  let S : State E n →ₗ[ℝ] State U n := T.toLinearMap.prodMap LinearMap.id
  have nz (s : State E n) (ne : s ≠ 0) : S s ≠ 0 := by
    rcases s with ⟨a,x,y⟩
    simpa [S,Prod.mk_eq_zero] using ne
  refine ⟨V.comp S,fun s ne => hv _ (nz s ne),?_⟩
  intro a x y u hu
  have t := b (T a) x y u (hu.imp_left (nz _))
  simpa only [QuadraticMap.comp_apply,S,LinearMap.prodMap_apply,LinearMap.id_apply,
    LinearEquiv.coe_coe,nextState,out,changeBasis,LinearMap.comp_apply,
    LinearEquiv.symm_apply_apply,map_add,map_smul] using t

theorem strict_necessity [FiniteDimensional ℝ E] (hs : Schur G) (hr : Robust G) :
    ∃ n : ℕ, 0 < n ∧ ∃ M : Block (n+1), M.transpose = M ∧ Certificate M ∧ StrictStorage G M := by
  obtain ⟨m,d,L,st⟩ := adapted G hs
  obtain ⟨r,hg,h⟩ := robust_change G (liftState G m) hr
  obtain ⟨n,hn⟩ := exists_nat_gt (2*α d r*L)
  exact ⟨n+1,Nat.succ_pos _,_,symmetric _ _ _,(prefix_iff _ _ _).mp (h (n+1)),
    strict_pull _ (strict_build st hg (by push_cast; linarith))⟩

end DiscreteIQC.Converse
