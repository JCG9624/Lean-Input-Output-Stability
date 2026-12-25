module
public import InputOutput.DiscreteTime.OZF
import Mathlib.Tactic.Ring

/-! # Finite-window converse for a scalar feedback loop
The coordinate order here is residual x first, output y second.
The reciprocal slope bound b = 1/κ is strictly positive.
-/
@[expose] public noncomputable section
namespace DiscreteIQC.Converse
open OZF Finset
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

structure Plant (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  A : E →ₗ[ℝ] E
  B : E
  C : E →ₗ[ℝ] ℝ
  b : ℝ
  pos : 0 < b

variable (G : Plant E)

def nextState (p : E) (u : ℝ) := G.A p + u • G.B
def out (p : E) (u : ℝ) := G.C p - G.b * u

def pred (y : Vec (n+1)) (i : Fin (n+1)) : E :=
  Fin.induction 0 (fun j p => nextState G p (y j.castSucc)) i

@[simp] theorem pred_zero (y : Vec (n+1)) : pred G y 0 = 0 := rfl
@[simp] theorem pred_succ (y : Vec (n+1)) (i : Fin n) :
    pred G y i.succ = nextState G (pred G y i.castSucc) (y i.castSucc) := by
  simp [pred]

def F (n : ℕ) : Vec (n+1) →ₗ[ℝ] Vec (n+1) where
  toFun y i := out G (pred G y i) (y i)
  map_add' x y := by
    funext i
    have e : pred G (x+y) i = pred G x i + pred G y i := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih => simp only [pred_succ,nextState,ih,map_add,Pi.add_apply,add_smul]; abel
    simp only [out,e,map_add,Pi.add_apply,mul_add]; ring
  map_smul' t y := by
    funext i
    have e : pred G (t • y) i = t • pred G y i := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih => simp [nextState,ih,smul_add,mul_smul]
    simp only [out,e,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def sq (x : Vec n) := ∑ i, (x i)^2

def allowed (φ : ℝ → ℝ) := Slope (fun s => G.b * φ s)

/-- Arbitrary s parametrises trajectories. The external disturbance is
s minus the strictly proper plant response from rest. -/
def Prefix (n : ℕ) (g : ℝ) := ∀ φ, allowed G φ → ∀ s : Vec (n+1),
  let y := φ ∘ s
  sq y ≤ g * sq (fun i => s i - G.C (pred G y i))

def Robust := ∃ g : ℝ, 0 < g ∧ ∀ n, Prefix G n g

def D (n : ℕ) : Matrix (Fin (n+1)) (Idx (n+1)) ℝ :=
  Matrix.of fun i => Sum.elim (fun j => if i = j then 1 else 0) (fun j => -LinearMap.toMatrix' (F G n) i j)
def Y (n : ℕ) : Matrix (Fin (n+1)) (Idx (n+1)) ℝ := Matrix.of fun i => Sum.elim (fun _ => 0) (fun j => if i = j then 1 else 0)
def P (n : ℕ) (g : ℝ) : Block (n+1) :=
  g • ((D G n).transpose * D G n) - (Y n).transpose * Y n

theorem symmetric (n : ℕ) (g : ℝ) : (P G n g).transpose = P G n g := by
  simp [P,Matrix.transpose_mul]

theorem value (g : ℝ) (x y : Vec (n+1)) :
    full (P G n g) x y = g * sq (x - F G n y) - sq y := by
  have hd : (D G n).mulVec (Sum.elim x y) = x - F G n y := by
    rw [← LinearMap.toMatrix'_mulVec (F G n)]
    funext i; simp [D,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,ite_mul,sum_neg_distrib,sub_eq_add_neg]
    simpa [Matrix.mulVec,dotProduct] using congrFun (LinearMap.toMatrix'_mulVec (F G n) y) i
  have hy : (Y n).mulVec (Sum.elim x y) = y := by
    funext i; simp [Y,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,ite_mul]
  rw [full,quad,P,Matrix.sub_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,dotProduct_sub,dotProduct_smul,Matrix.dotProduct_mulVec,
    Matrix.dotProduct_mulVec _ (Y n).transpose,Matrix.vecMul_transpose,Matrix.vecMul_transpose,hd,hy]
  simp [dotProduct,sq,pow_two]

theorem prefix_iff (n : ℕ) (g : ℝ) : Prefix G n g ↔ Certificate (P G n g) := by
  rw [← full_iff]
  constructor
  · intro h x y hk
    have hs : K x (G.b • y) := by
      have e (i : Fin (n+2)) : anchor (G.b • y) i = G.b * anchor y i := by
        cases i using Fin.cases <;> simp
      intro i j
      rw [e,e,← mul_sub,mul_left_comm]
      exact mul_nonneg G.pos.le (hk i j)
    let φ := fun r => interp (G.b • y) x r / G.b
    have hp : allowed G φ := by
      have e : (fun r => G.b * φ r) = interp (G.b • y) x := by
        funext r; exact mul_div_cancel₀ _ G.pos.ne'
      rw [allowed,e]
      exact interp_slope hs.swap
    let s := fun i => x i + G.b * y i
    have e : φ ∘ s = y := by
      funext i
      have hi := interp_eq hs.swap i.succ
      simp only [anchor_succ,Pi.smul_apply,smul_eq_mul] at hi
      change interp _ _ (x i + G.b * y i) / G.b = y i
      rw [add_comm (x i),hi,mul_div_cancel_left₀ _ G.pos.ne']
    have hh := h φ hp s
    dsimp only at hh
    rw [e] at hh
    have eq : x - F G n y = fun i => s i - G.C (pred G y i) := by
      funext i
      change x i - (G.C (pred G y i) - G.b*y i) = x i + G.b*y i - _
      ring
    rw [value,eq]
    exact sub_nonneg.mpr hh
  · intro h φ hp s
    let y := φ ∘ s
    let x := fun i => s i - G.b*y i
    have hk : K x y := by
      have ht := (graph hp s).swap
      have e (i : Fin (n+2)) : anchor ((fun r => G.b*φ r) ∘ s) i = G.b * anchor y i := by
        cases i using Fin.cases <;> simp [y]
      intro i j
      have hh := ht i j
      rw [e,e,← mul_sub,mul_left_comm] at hh
      exact nonneg_of_mul_nonneg_right hh G.pos
    have hh := h x y hk
    have eq : x - F G n y = fun i => s i - G.C (pred G y i) := by
      funext i
      change s i - G.b*y i - (G.C (pred G y i) - G.b*y i) = _
      ring
    rw [value,eq] at hh
    exact sub_nonneg.mp hh

/-- A dissipation description of the open-loop plant in contractive
coordinates. No closed-loop hypothesis occurs in this condition. -/
def Stable (d L : ℝ) := 0 < d ∧ 0 < L ∧ ∀ p u r,
    d * ‖nextState G p u + r‖^2 + ‖p‖^2 + (G.C p)^2 ≤
      d * ‖p‖^2 + L * (u^2 + ‖r‖^2)

def err (p : Fin (n+1) → E) (x y : Vec n) (i : Fin n) :=
  ‖p i.succ - nextState G (p i.castSucc) (y i)‖^2 +
    (x i - out G (p i.castSucc) (y i))^2

theorem err_nn (p : Fin (n+1) → E) (x y : Vec n) (i : Fin n) :
    0 ≤ err G p x y i := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem telescope (a : Vec (n+1)) :
    ∑ i : Fin n, (a i.castSucc - a i.succ) = a 0 - a (Fin.last n) := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ a,Fin.sum_univ_castSucc a]

variable {G} {d L : ℝ}

theorem residual_bound (hs : Stable G d L) (p : Fin (n+1) → E) (x y : Vec (n+1)) :
    sq (x - F G n y) ≤ 2*d*‖p 0‖^2 +
      (2*L+2) * ∑ i : Fin n, err G p (Fin.init x) (Fin.init y) i +
      2 * (x (Fin.last n) - out G (p (Fin.last n)) (y (Fin.last n)))^2 := by
  let e := fun i => p i - pred G y i
  let r := fun i : Fin n => p i.succ - nextState G (p i.castSucc) (y i.castSucc)
  let f := fun i => x i - out G (p i) (y i)
  have he (i : Fin n) : nextState G (e i.castSucc) 0 + r i = e i.succ := by
    simp only [e,r,pred_succ,nextState,map_sub,zero_smul]; abel
  have b (i : Fin (n+1)) :
      ((x - F G n y) i)^2 ≤ 2*(G.C (e i))^2 + 2*(f i)^2 := by
    have eq : (x - F G n y) i = G.C (e i) + f i := by
      change x i - out G (pred G y i) (y i) = _
      simp only [e,f,out,map_sub]; ring
    rw [eq]
    nlinarith [sq_nonneg (G.C (e i) - f i)]
  have step (i : Fin n) :
      ((x - F G n y) i.castSucc)^2 ≤
        (2*d*‖e i.castSucc‖^2 - 2*d*‖e i.succ‖^2) +
        (2*L+2)*err G p (Fin.init x) (Fin.init y) i := by
    have a := hs.2.2 (e i.castSucc) 0 (r i)
    rw [he] at a
    change _ ≤ _ + (2*L+2)*(‖r i‖^2 + f i.castSucc ^2)
    nlinarith only [a,b i.castSucc,sq_nonneg ‖e i.castSucc‖,sq_nonneg ‖r i‖,
      mul_nonneg hs.2.1.le (sq_nonneg (f i.castSucc))]
  have hh := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_add_distrib,← mul_sum,telescope (fun i => 2*d*‖e i‖^2)] at hh
  have e0 : e 0 = p 0 := by simp [e]
  rw [e0] at hh
  have a := hs.2.2 (e (Fin.last n)) 0 0
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at a
  rw [sq,Fin.sum_univ_castSucc]
  change _ ≤ _ + 2 * f (Fin.last n)^2
  nlinarith only [hh,a,b (Fin.last n),sq_nonneg ‖e (Fin.last n)‖,
    mul_nonneg hs.1.le (sq_nonneg ‖nextState G (e (Fin.last n)) 0‖)]

def up (a : Vec n) := ∑ i, ((i.val:ℝ)+1) * a i
def down (a : Vec n) := ∑ i, ((n:ℝ)-i.val) * a i

theorem up_shift (a : Vec (n+1)) :
    up (Fin.tail a) - up (Fin.init a) =
      (n:ℝ)*a (Fin.last n) - ∑ i : Fin n, a i.castSucc := by
  have e := Fin.sum_univ_succ (fun i : Fin (n+1) => (i.val:ℝ)*a i)
  rw [Fin.sum_univ_castSucc] at e
  simp only [Fin.val_zero,Nat.cast_zero,zero_mul,zero_add,Fin.val_castSucc,
    Fin.val_last,Fin.val_succ,Nat.cast_add,Nat.cast_one] at e
  unfold up
  simp only [Fin.tail,Fin.init]
  rw [← e]
  simp only [add_mul,one_mul,sum_add_distrib]
  ring

theorem down_shift (a : Vec (n+1)) :
    down (Fin.tail a) - down (Fin.init a) =
      ∑ i, a i - ((n:ℝ)+1)*a 0 := by
  have e := up_shift a
  have eq (b : Vec n) : down b = ((n:ℝ)+1)*(∑ i, b i) - up b := by
    rw [down,up,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [eq,eq]
  simp only [Fin.tail,Fin.init] at *
  linarith [Fin.sum_univ_succ a,Fin.sum_univ_castSucc a,
    congrArg (fun r : ℝ => (n:ℝ)*r) (Fin.sum_univ_succ a),
    congrArg (fun r : ℝ => (n:ℝ)*r) (Fin.sum_univ_castSucc a)]

def α (d g : ℝ) := 2*g*d+1
def R (d L g : ℝ) := α d g * L + g*(2*L+2)+1
def cost (G : Plant E) (d L g : ℝ) (p : Fin (n+1) → E) (x y : Vec n) :=
  α d g*d*‖p 0‖^2 + R d L g * up (err G p x y) + down (fun i => (y i)^2)/2

theorem cost_nn (hs : Stable G d L) {g : ℝ} (hg : 0 < g)
    (p : Fin (n+1) → E) (x y : Vec n) : 0 ≤ cost G d L g p x y := by
  have hd := hs.1
  have hl := hs.2.1
  have a : 0 ≤ up (err G p x y) := sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (err_nn G p x y i)
  have b : 0 ≤ down (fun i => (y i)^2) := sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast i.isLt.le)) (sq_nonneg _)
  unfold cost R α
  positivity

theorem dissipation (hs : Stable G d L) {g : ℝ} (hg : 0 < g)
    (hn : 2*α d g*L ≤ (n:ℝ)+1)
    (p : Fin (n+2) → E) (x y : Vec (n+1)) :
    cost G d L g (Fin.tail p) (Fin.tail x) (Fin.tail y) -
      cost G d L g (Fin.init p) (Fin.init x) (Fin.init y) +
      full (P G n g) x y ≤
      (R d L g * n + 2*g + α d g * L) * err G p x y (Fin.last n) -
      (‖p 0‖^2 + (∑ i : Fin n, err G p x y i.castSucc) + sq y / 2) := by
  let e := err G p x y
  let s := fun i => y i ^ 2
  have hd := hs.1
  have hl := hs.2.1
  have ha : 0 < α d g := by unfold α; positivity
  have h0 := hs.2.2 (p 0) (y 0) (p (Fin.succ (0:Fin (n+1))) - nextState G (p 0) (y 0))
  rw [add_sub_cancel] at h0
  have h1 : α d g * d * ‖Fin.tail p 0‖^2 - α d g * d * ‖Fin.init p 0‖^2 ≤
      α d g * L * (s 0 + e 0) - α d g * ‖p 0‖^2 := by
    have hh : d * ‖Fin.tail p 0‖^2 + ‖p 0‖^2 ≤ d*‖p 0‖^2 + L*(s 0 + e 0) := by
      change d * ‖p (Fin.succ (0:Fin (n+1)))‖^2 + ‖p 0‖^2 ≤
        d*‖p 0‖^2 + L*((y 0)^2 + (‖p (Fin.succ (0:Fin (n+1))) - nextState G (p 0) (y 0)‖^2 +
          (x 0 - out G (p 0) (y 0))^2))
      nlinarith only [h0,sq_nonneg (G.C (p 0)),mul_nonneg hl.le (sq_nonneg (x 0-out G (p 0) (y 0)))]
    have hi : Fin.init p 0 = p 0 := rfl
    rw [hi]
    linarith only [mul_le_mul_of_nonneg_left hh ha.le]
  have h2 := residual_bound hs (Fin.init p) x y
  have he : (x (Fin.last n) - out G (Fin.init p (Fin.last n)) (y (Fin.last n)))^2 ≤
      e (Fin.last n) := le_add_of_nonneg_left (sq_nonneg _)
  have h3 : sq (x - F G n y) ≤ 2*d*‖p 0‖^2 +
      (2*L+2)*(∑ i : Fin n, e i.castSucc) + 2*e (Fin.last n) := by
    exact h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num)))
  have hb : e 0 ≤ ∑ i, e i := single_le_sum (fun i _ => err_nn G p x y i) (mem_univ _)
  rw [Fin.sum_univ_castSucc] at hb
  have hu := up_shift e
  have hv := down_shift s
  rw [value,cost,cost]
  change α d g*d*‖Fin.tail p 0‖^2 + R d L g * up (Fin.tail e) + down (Fin.tail s)/2 -
    (α d g*d*‖Fin.init p 0‖^2 + R d L g * up (Fin.init e) + down (Fin.init s)/2) +
    (g*sq (x - F G n y) - ∑ i, s i) ≤
    (R d L g * n + 2*g + α d g * L) * e (Fin.last n) -
    (‖p 0‖^2 + (∑ i : Fin n, e i.castSucc) + (∑ i, s i)/2)
  have h4 := mul_le_mul_of_nonneg_right hn (show 0 ≤ s 0 from sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left hb (mul_pos ha hl).le
  have h6 := congrArg (fun r => R d L g * r) hu
  have h7 := mul_le_mul_of_nonneg_left h3 hg.le
  unfold R α at *
  linarith only [h1,h4,h5,h6,h7,hv]

section Elimination
variable {U T : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup T] [Module ℝ T]

/-- Minimise a quadratic history cost over the unobserved coordinates.
Stationarity is a linear equation in the dual of the hidden space. -/
theorem eliminate (Q : QuadraticForm ℝ (U × T)) (hn : ∀ z, 0 ≤ Q z)
    (hp : ∀ u, Q (u,0) = 0 → u = 0) :
    ∃ V : QuadraticForm ℝ T, (∀ s, 0 ≤ V s) ∧
      (∀ s, ∃ u, V s = Q (u,s)) ∧ ∀ u s, V s ≤ Q (u,s) := by
  let I := LinearMap.inl ℝ U T
  let J := LinearMap.inr ℝ U T
  let H := Q.polarBilin.compl₂ I
  let A := H.comp I
  have he (z w : U × T) : Q.polarBilin z w = Q (z+w) - Q z - Q w := rfl
  have inj : Function.Injective A := by
    intro u v huv
    have hz : A (u-v) = 0 := by rw [map_sub,huv,sub_self]
    have h := LinearMap.congr_fun hz (u-v)
    change Q.polarBilin (I (u-v)) (I (u-v)) = 0 at h
    rw [he,← two_smul ℝ,QuadraticMap.map_smul] at h
    apply sub_eq_zero.mp
    apply hp
    change Q (I (u-v)) = 0
    simp only [smul_eq_mul] at h
    linarith
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := U)).symm).mp inj
  let e := LinearEquiv.ofBijective A ⟨inj,surj⟩
  let b := e.symm.toLinearMap.comp (-(H.comp J))
  let f := I.comp b + J
  refine ⟨Q.comp f, fun s => hn _, fun s => ⟨b s, ?_⟩, ?_⟩
  · simp [f,I,J]
  intro u s
  have eq : H (f s) = 0 := by
    have a : H (I (b s)) = -(H (J s)) := e.apply_symm_apply _
    simp only [f,LinearMap.add_apply,LinearMap.comp_apply,map_add,a,neg_add_cancel]
  have hw := LinearMap.congr_fun eq (u - b s)
  change Q.polarBilin (f s) (I (u-b s)) = 0 at hw
  have add : f s + I (u-b s) = (u,s) := by
    simp [f,I,J,Prod.mk_add_mk]
  rw [he,add] at hw
  rw [QuadraticMap.comp_apply]
  linarith [hn (I (u-b s))]
end Elimination

abbrev State (E : Type) (n : ℕ) := E × Vec n × Vec n
abbrev Hist (E : Type) (n : ℕ) := (Fin n → E) × State E n

def coord (i : Fin (n+1)) : Hist E n →ₗ[ℝ] E where
  toFun z := Fin.snoc (α := fun _ => E) z.1 z.2.1 i
  map_add' x y := by cases i using Fin.lastCases <;> simp
  map_smul' t x := by cases i using Fin.lastCases <;> simp

def dev (G : Plant E) (i : Fin n) : Hist E n →ₗ[ℝ] E where
  toFun z := coord i.succ z - nextState G (coord i.castSucc z) (z.2.2.2 i)
  map_add' x y := by simp [nextState,add_smul]; abel
  map_smul' t x := by simp [nextState,smul_sub,smul_add,mul_smul]

def noise (G : Plant E) (i : Fin n) : Hist E n →ₗ[ℝ] ℝ where
  toFun z := z.2.2.1 i - out G (coord i.castSucc z) (z.2.2.2 i)
  map_add' x y := by simp [out]; ring
  map_smul' t x := by simp [out]; ring

def sample (i : Fin n) : Hist E n →ₗ[ℝ] ℝ where
  toFun z := z.2.2.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def normQ {U : Type} [AddCommGroup U] [Module ℝ U] (f : U →ₗ[ℝ] E) : QuadraticForm ℝ U :=
  (LinearMap.BilinMap.toQuadraticMap (innerₗ E)).comp f

theorem normQ_apply {U : Type} [AddCommGroup U] [Module ℝ U] (f : U →ₗ[ℝ] E) (u : U) :
    normQ f u = ‖f u‖^2 := real_inner_self_eq_norm_sq _

def historyQ (G : Plant E) (n : ℕ) (d L g : ℝ) : QuadraticForm ℝ (Hist E n) :=
  (α d g*d) • normQ (coord 0) +
  R d L g • (∑ i : Fin n, ((i.val:ℝ)+1) • (normQ (dev G i) + normQ (noise G i))) +
  (1/2:ℝ) • ∑ i : Fin n, ((n:ℝ)-i.val) • normQ (sample i)

theorem history_eval (G : Plant E) (d L g : ℝ) (z : Hist E n) :
    historyQ G n d L g z = cost G d L g (Fin.snoc z.1 z.2.1) z.2.2.1 z.2.2.2 := by
  simp only [historyQ,add_apply,smul_apply,sum_apply,normQ_apply,Real.norm_eq_abs,sq_abs,
    smul_eq_mul,cost,up,down,err]
  rw [one_div,inv_mul_eq_div]
  rfl

theorem cost_kernel (hs : Stable G d L) {g : ℝ} (hg : 0 < g) (p : Fin (n+1) → E)
    (h : cost G d L g p 0 0 = 0) : p = 0 := by
  have hd := hs.1
  have hl := hs.2.1
  have ha : 0 < α d g * d := by unfold α; positivity
  have hr : 0 < R d L g := by unfold R α; positivity
  have hn (i : Fin n) : 0 ≤ ((i.val:ℝ)+1)*err G p 0 0 i :=
    mul_nonneg (by positivity) (err_nn _ _ _ _ i)
  have hu : 0 ≤ up (err G p 0 0) := sum_nonneg fun i _ => hn i
  simp only [cost,down,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,sum_const_zero,zero_div,add_zero] at h
  have h0 : p 0 = 0 := by
    by_contra hp
    linarith [mul_pos ha (pow_pos (norm_pos_iff.mpr hp) 2),mul_nonneg hr.le hu]
  rw [h0,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at h
  have hu0 := (mul_eq_zero.mp h).resolve_left hr.ne'
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have he := (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hu0 i (mem_univ _)
    have hi := (mul_eq_zero.mp he).resolve_left (by positivity)
    simpa [err,ih,nextState,out] using hi

theorem storage [FiniteDimensional ℝ E] (hs : Stable G d L) (n : ℕ) {g : ℝ} (hg : 0 < g) :
    ∃ V : QuadraticForm ℝ (State E n), (∀ s, 0 ≤ V s) ∧
      (∀ s, ∃ p : Fin (n+1) → E, p (Fin.last n) = s.1 ∧
        V s = cost G d L g p s.2.1 s.2.2) ∧
      ∀ p : Fin (n+1) → E, ∀ x y, V (p (Fin.last n),x,y) ≤ cost G d L g p x y := by
  have hn : ∀ z, 0 ≤ historyQ G n d L g z := by
    intro z; rw [history_eval]; exact cost_nn hs hg _ _ _
  have hp : ∀ u, historyQ G n d L g (u,0) = 0 → u = 0 := by
    intro u h
    rw [history_eval] at h
    have e := cost_kernel hs hg (Fin.snoc u (0:E)) h
    funext i
    simpa using congrFun e i.castSucc
  obtain ⟨V,hv,he,hb⟩ := eliminate _ hn hp
  refine ⟨V,hv,?_,?_⟩
  · intro s
    obtain ⟨u,hu⟩ := he s
    exact ⟨Fin.snoc u s.1,Fin.snoc_last _ _,hu.trans (history_eval _ _ _ _ _)⟩
  · intro p x y
    have h := hb (Fin.init p) (p (Fin.last n),x,y)
    rw [history_eval] at h
    simpa only [Fin.snoc_init_self] using h

theorem strict_bound (hs : Stable G d L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : Fin (n+1) → E) (x y : Vec n) (u : ℝ),
      ε*(‖p (Fin.last n)‖^2 + sq x + sq y + u^2) ≤
        ‖p 0‖^2 + (∑ i, err G p x y i) + (sq y + u^2)/2 := by
  let k := 4*L+4+4*G.b^2
  have hd := hs.1
  have hl := hs.2.1
  have hk : 0 < k := by unfold k; positivity
  let J := 4*d+2*k+2
  have hj : 0 < J := by unfold J; positivity
  refine ⟨min (4*d) 1 / J,by positivity,?_⟩
  intro p x y u
  have hh (i : Fin n) : (x i)^2 ≤
      (4*d*‖p i.castSucc‖^2 - 4*d*‖p i.succ‖^2) + k*(err G p x y i + (y i)^2) := by
    let a := G.C (p i.castSucc)
    let b := G.b*y i
    let r := p i.succ - nextState G (p i.castSucc) (y i)
    have h := hs.2.2 (p i.castSucc) (y i) r
    rw [show nextState G (p i.castSucc) (y i) + r = p i.succ from add_sub_cancel _ _] at h
    have h' : (x i)^2 ≤ 4*a^2+4*b^2+4*(x i-(a-b))^2 := by
      nlinarith [sq_nonneg (a+b),sq_nonneg (x i-2*(a-b))]
    change _ ≤ _ + (4*L+4+4*G.b^2)*((‖r‖^2+(x i-(a-b))^2)+(y i)^2)
    have hL := mul_nonneg hl.le (sq_nonneg (x i-(a-b)))
    have hb := mul_nonneg (sq_nonneg G.b) (err_nn G p x y i)
    unfold err out at hb
    dsimp only [a,b,r] at *
    nlinarith only [h,h',sq_nonneg ‖p i.castSucc‖,sq_nonneg ‖r‖,sq_nonneg (y i),
      hL,hb]
  have ht := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,telescope (fun i => 4*d*‖p i‖^2)] at ht
  have he := sum_nonneg (s:=univ) (fun i _ => err_nn G p x y i)
  have hy : 0 ≤ sq y := sum_nonneg fun _ _ => sq_nonneg _
  have hx : 0 ≤ sq x := sum_nonneg fun _ _ => sq_nonneg _
  change sq x ≤ _ + k*(_ + sq y) at ht
  rw [div_mul_eq_mul_div,div_le_iff₀ hj]
  unfold J
  linarith only [ht,he,hy,sq_nonneg (u),sq_nonneg ‖p 0‖,
    mul_le_mul_of_nonneg_right (min_le_left (4*d) 1) (sq_nonneg ‖p (Fin.last n)‖),
    mul_le_mul_of_nonneg_right (min_le_right (4*d) 1) (add_nonneg (add_nonneg hx hy) (sq_nonneg u)),
    mul_nonneg hk.le he,mul_nonneg hk.le (sq_nonneg u),mul_nonneg hk.le (sq_nonneg ‖p 0‖),
    mul_nonneg hd.le he,mul_nonneg hd.le hy,mul_nonneg hd.le (sq_nonneg u)]

def append (x : Vec n) (u : ℝ) : Vec (n+1) := Fin.snoc x u

def Storage (G : Plant E) (M : Block (n+1)) :=
  ∃ V : QuadraticForm ℝ (State E n), (∀ s, 0 ≤ V s) ∧
    ∃ ε H : ℝ, 0 < ε ∧ 0 < H ∧ ∀ (p : E) (x y : Vec n) (u w : ℝ),
      let X := append x (out G p u + w)
      let Y' := append y u
      V (nextState G p u,Fin.tail X,Fin.tail Y') - V (p,x,y) + full M X Y' ≤
        H*w^2 - ε*(‖p‖^2 + sq x + sq y + u^2)

theorem build_storage [FiniteDimensional ℝ E] (hs : Stable G d L) {g : ℝ} (hg : 0 < g)
    (hn : 2*α d g*L ≤ (n:ℝ)+1) : Storage G (P G n g) := by
  obtain ⟨V,hv,he,hb⟩ := storage hs n hg
  obtain ⟨ε,hε,hstrict⟩ := strict_bound (n:=n) hs
  have hd := hs.1
  have hl := hs.2.1
  refine ⟨V,hv,ε,R d L g * n + 2*g + α d g * L,hε,by unfold R α; positivity,?_⟩
  intro a x y u w X Y'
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
    simp [X,Y',append]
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
  linarith only [hc,ht,h,hq]

def Feasible (G : Plant E) := ∃ n : ℕ, ∃ M : Block (n+1),
  M.transpose = M ∧ Certificate M ∧ Storage G M

theorem converse [FiniteDimensional ℝ E] (hs : Stable G d L) (hr : Robust G) : Feasible G := by
  obtain ⟨g,hg,h⟩ := hr
  obtain ⟨n,hn⟩ := exists_nat_gt (2*α d g*L)
  exact ⟨n,P G n g,symmetric G n g,(prefix_iff G n g).mp (h n),build_storage hs hg (by linarith)⟩

def residual (G : Plant E) (φ : ℝ → ℝ) (s : Vec n) : Vec n := fun i => s i - G.b*φ (s i)

theorem graph_nn {M : Block n} (hm : Certificate M) {φ : ℝ → ℝ} (hp : allowed G φ)
    (s : Vec n) : 0 ≤ full M (residual G φ s) (φ ∘ s) := by
  rw [← full_iff] at hm
  apply hm
  have ht := (graph hp s).swap
  have e (i : Fin (n+1)) : anchor ((fun r => G.b*φ r) ∘ s) i = G.b * anchor (φ ∘ s) i := by
    cases i using Fin.cases <;> simp
  intro i j
  have hh := ht i j
  rw [e,e,← mul_sub,mul_left_comm] at hh
  exact nonneg_of_mul_nonneg_right hh G.pos

theorem sufficient (hf : Feasible G) : Robust G := by
  obtain ⟨n,M,_,hm,V,hv,ε,H,hε,hH,step⟩ := hf
  refine ⟨H/ε,by positivity,?_⟩
  intro m φ hp s
  let W := fun (a : E) (t : Vec n) => V (a,residual G φ t,φ ∘ t)
  have one (a : E) (t : Vec n) (r : ℝ) :
      W (nextState G a (φ r)) (Fin.tail (append t r)) - W a t +
        ε*(φ r)^2 ≤ H*(r-G.C a)^2 := by
    have h := step a (residual G φ t) (φ ∘ t) (φ r) (r-G.C a)
    dsimp only at h
    have hx : append (residual G φ t) (out G a (φ r) + (r-G.C a)) =
        residual G φ (append t r) := by
      funext i
      cases i using Fin.lastCases <;> simp [append,residual,out]
    have hy : append (φ ∘ t) (φ r) = φ ∘ append t r := by
      funext i
      cases i using Fin.lastCases <;> simp [append]
    rw [hx,hy] at h
    have nn (v : Vec n) : 0 ≤ sq v := sum_nonneg fun _ _ => sq_nonneg _
    have ht : 0 ≤ ε*(‖a‖^2 + sq (residual G φ t) + sq (φ ∘ t)) :=
      mul_nonneg hε.le (add_nonneg (add_nonneg (sq_nonneg _) (nn _)) (nn _))
    change V (_,Fin.tail (residual G φ (append t r)),Fin.tail (φ ∘ append t r)) -
      V (a,residual G φ t,φ ∘ t) + _ ≤ _
    linarith only [h,ht,graph_nn hm hp (append t r)]
  have many (k : ℕ) (p : Fin (k+1) → E) (z : Vec k) (t : Vec n)
      (dyn : ∀ i : Fin k, p i.succ = nextState G (p i.castSucc) (φ (z i))) :
      ε*sq (φ ∘ z) ≤ W (p 0) t + H*sq (fun i => z i - G.C (p i.castSucc)) := by
    induction k generalizing t with
    | zero => simpa [sq] using hv (p 0,residual G φ t,φ ∘ t)
    | succ k ih =>
      have h := ih (Fin.tail p) (Fin.tail z) (Fin.tail (append t (z 0))) (fun i => dyn i.succ)
      have h0 := one (p 0) t (z 0)
      rw [show p 0 = p (Fin.castSucc (0 : Fin (k+1))) from rfl,← dyn 0] at h0
      unfold sq
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
      simp only [sq,Fin.tail,Function.comp_apply] at h ⊢
      linarith! only [h,h0]
  let p : Fin (m+2) → E := Fin.snoc (pred G (φ ∘ s))
    (nextState G (pred G (φ ∘ s) (Fin.last m)) (φ (s (Fin.last m))))
  have e (i : Fin (m+1)) : p i.castSucc = pred G (φ ∘ s) i := by simp [p]
  have dyn (i : Fin (m+1)) : p i.succ = nextState G (p i.castSucc) (φ (s i)) := by
    rw [e]
    cases i using Fin.lastCases with
    | last => change p (Fin.last (m+1)) = _; simp [p]
    | cast i => exact (e i.succ).trans (pred_succ _ _ _)
  have h := many (m+1) p s 0 dyn
  have hz : φ 0 = 0 := (mul_eq_zero.mp hp.1).resolve_left G.pos.ne'
  have hw : W (p 0) 0 = 0 := by
    have h0 : p 0 = 0 := e 0
    have eq : (p 0,residual G φ (0 : Vec n),φ ∘ (0 : Vec n)) = (0 : State E n) := by
      ext <;> simp [h0,residual,hz]
    unfold W
    rw [eq,map_zero]
  simp only [hw,zero_add,e] at h
  dsimp only
  rw [div_mul_eq_mul_div,le_div_iff₀ hε,mul_comm _ ε]
  exact h

theorem robust_iff [FiniteDimensional ℝ E] (hs : Stable G d L) :
    Robust G ↔ Feasible G := ⟨converse hs,sufficient⟩

theorem one_window_iff [FiniteDimensional ℝ E] (hs : Stable G d L) :
    Robust G ↔ ∃ g : ℝ, 0 < g ∧ ∃ n : ℕ, 2*α d g*L ≤ (n:ℝ)+1 ∧ Certificate (P G n g) := by
  constructor
  · rintro ⟨g,hg,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (2*α d g*L)
    exact ⟨g,hg,n,by linarith,(prefix_iff G n g).mp (h n)⟩
  · rintro ⟨g,hg,n,hn,hm⟩
    exact sufficient ⟨n,P G n g,symmetric G n g,hm,build_storage hs hg hn⟩

/-- Lecture 14, (14.1), at zero external disturbance. -/
theorem free_plant [FiniteDimensional ℝ E] (hs : Stable G d L) (hr : Robust G) :
    ∃ n : ℕ, ∃ M : Block (n+1), M.transpose = M ∧ Certificate M ∧
    ∃ V : QuadraticForm ℝ (State E n), (∀ s, 0 ≤ V s) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p : E) (x y : Vec n) (u : ℝ),
      let X := append x (out G p u)
      let Y' := append y u
      V (nextState G p u,Fin.tail X,Fin.tail Y') - V (p,x,y) + full M X Y' ≤
        -ε*(‖p‖^2 + sq x + sq y + u^2) := by
  obtain ⟨n,M,hM,hc,V,hv,ε,H,hε,_,h⟩ := converse hs hr
  refine ⟨n,M,hM,hc,V,hv,ε,hε,?_⟩
  intro p x y u
  simpa using h p x y u 0

namespace Example

/-- Nonzero plant with transfer function z⁻¹/2 and κ = 1. -/
def delay : Plant ℝ := ⟨0,1,(1/2:ℝ) • LinearMap.id,1,one_pos⟩

theorem stable : Stable delay 2 4 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro p u r
  simp [nextState,delay,Real.norm_eq_abs]
  nlinarith [sq_nonneg (u-r)]

theorem feasible : Feasible delay := by
  refine ⟨0,P delay 0 1,symmetric _ _ _,(prefix_iff _ _ _).mp ?_,
    (3/4:ℝ) • normQ (LinearMap.fst ℝ ℝ (Vec 0 × Vec 0)),?_,1/4,2,
    by norm_num,by norm_num,?_⟩
  · intro φ hp s
    have h := graph hp s (Fin.succ 0) 0
    rw [anchor_succ,anchor_succ] at h
    simp [delay] at h
    simp [sq,delay]
    nlinarith [sq_nonneg (s 0 - φ (s 0))]
  · intro s
    rw [smul_apply,smul_eq_mul,normQ_apply]
    positivity
  · intro p x y u w
    dsimp only
    rw [value]
    simp [smul_apply,normQ_apply,sq,F,append,nextState,out,delay,Real.norm_eq_abs]
    have e (v : Vec 0) (r : ℝ) : append v r 0 = r := by
      change append v r (Fin.last 0) = _
      exact Fin.snoc_last (α := fun _ => ℝ) r v
    unfold append at e
    rw [e,e]
    norm_num
    nlinarith [sq_nonneg (p-2*w)]

theorem robust : Robust delay := sufficient feasible

end Example

/-- In a contractive realisation the open-loop constants always exist. -/
theorem stable_of_contraction [FiniteDimensional ℝ E] {ρ : ℝ} (hr : ρ < 1)
    (ha : ∀ p, ‖G.A p‖^2 ≤ ρ*‖p‖^2) : ∃ d L, Stable G d L := by
  let c := ‖G.C.toContinuousLinearMap‖
  let d := (2+c^2)/(1-ρ)
  have hd : 0 < d := div_pos (by positivity) (by linarith)
  have he : d*(1-ρ) = 2+c^2 := div_mul_cancel₀ _ (by linarith)
  refine ⟨d,(d+d^2)*(2*‖G.B‖^2+2),hd,by positivity,?_⟩
  intro p u r
  let v := u • G.B + r
  have hc : (G.C p)^2 ≤ (c*‖p‖)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (G.C.toContinuousLinearMap.le_opNorm p) 2
  have drop : d*‖G.A p‖^2 + 2*‖p‖^2 + (G.C p)^2 ≤ d*‖p‖^2 := by
    linarith only [hc,mul_le_mul_of_nonneg_left (ha p) hd.le,
      congrArg (fun t => t*‖p‖^2) he]
  have hv : ‖v‖^2 ≤ (2*‖G.B‖^2+2)*(u^2+‖r‖^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u • G.B) r) 2
    rw [norm_smul,Real.norm_eq_abs] at h
    have ht := sq_nonneg (|u| * ‖G.B‖-‖r‖)
    have h' : ‖v‖^2 ≤ 2*(|u| * ‖G.B‖)^2 + 2*‖r‖^2 := by
      unfold v; linarith
    rw [mul_pow,sq_abs] at h'
    linarith only [h',sq_nonneg u,sq_nonneg (‖G.B‖*‖r‖)]
  have hA : ‖G.A p‖^2 ≤ ‖p‖^2 := (ha p).trans (mul_le_of_le_one_left (sq_nonneg _) hr.le)
  unfold nextState
  rw [add_assoc (G.A p)]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (G.A p) v) 2
  change d * ‖G.A p + v‖^2 + _ + _ ≤ _
  linarith only [drop,hA,mul_le_mul_of_nonneg_left h hd.le,sq_nonneg (‖G.A p‖-d*‖v‖),
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ d+d^2)]

theorem contractive_iff [FiniteDimensional ℝ E] {ρ : ℝ} (hr : ρ < 1)
    (ha : ∀ p, ‖G.A p‖^2 ≤ ρ*‖p‖^2) : Robust G ↔ Feasible G := by
  obtain ⟨_,_,hs⟩ := stable_of_contraction hr ha
  exact robust_iff hs

end DiscreteIQC.Converse
