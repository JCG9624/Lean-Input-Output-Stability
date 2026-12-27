import StrictStorage

/-! Linearly increasing weights. Each suffix retains its actual initial state. -/
noncomputable section
namespace DiscreteIQC.Converse.Weighted
open OZF Finset
set_option maxHeartbeats 1400000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : Plant E} {n : ℕ} {d L g : ℝ}

def energy (x : Vec n) := up (fun i => (x i)^2)

theorem split (x : Vec (n+1)) : energy x = sq x + energy (Fin.tail x) := by
  unfold energy up sq
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => (x i)^2)]
  simp only [Fin.val_zero,Nat.cast_zero,zero_add,one_mul,Fin.val_succ,Nat.cast_add,
    Nat.cast_one,add_mul,sum_add_distrib,Fin.tail]
  ring

theorem tailK {x y : Vec (n+1)} (h : K x y) : K (Fin.tail x) (Fin.tail y) := by
  let f : Fin (n+1) → Fin (n+2) := Fin.cases 0 (fun i => i.succ.succ)
  have a (v : Vec (n+1)) (i : Fin (n+1)) : anchor (Fin.tail v) i = anchor v (f i) := by
    cases i using Fin.cases <;> simp [f,Fin.tail]
  intro i j
  rw [a,a,a,a]
  exact h _ _

def drives (G : Plant E) (p : Fin (n+1) → E) (y : Vec (n+1)) :=
  ∀ i : Fin n, p i.succ = nextState G (p i.castSucc) (y i.castSucc)

def dist (G : Plant E) (p : Fin (n+1) → E) (x y : Vec (n+1)) : Vec (n+1) :=
  fun i => x i - out G (p i) (y i)

theorem gain (h : ∀ m, Prefix G m g) {x y : Vec (n+1)} (k : K x y) :
    sq y ≤ g * sq (x - F G n y) := by
  have hh := (full_iff _).mpr ((prefix_iff _ _ _).mp (h n)) x y k
  rw [value] at hh
  exact sub_nonneg.mp hh

theorem restart (hs : Stable G d L) {p : Fin (n+1) → E} {x y : Vec (n+1)}
    (hp : drives G p y) :
    sq (x - F G n y) ≤ 2*d*‖p 0‖^2 + (2*L+2)*sq (dist G p x y) := by
  have a (i : Fin n) : err G p (Fin.init x) (Fin.init y) i =
      (dist G p x y i.castSucc)^2 := by
    simp [err,Fin.init,hp i,dist]
  refine (residual_bound hs p x y).trans ?_
  simp_rw [a]
  rw [sq,Fin.sum_univ_castSucc]
  have b := mul_nonneg hs.2.1.le (sq_nonneg (dist G p x y (Fin.last n)))
  unfold dist at *
  linarith only [b]

theorem suffixes (hs : Stable G d L) (hg : 0 < g) (h : ∀ m, Prefix G m g)
    {p : Fin (n+1) → E} {x y : Vec (n+1)} (hp : drives G p y) (k : K x y) :
    energy y ≤ g*(2*L+2)*energy (dist G p x y) + (2*g*d)*(∑ i, ‖p i‖^2) := by
  induction n with
  | zero =>
    have b := (gain h k).trans (mul_le_mul_of_nonneg_left (restart hs hp) hg.le)
    simp [energy,up,sq] at b ⊢
    linarith only [b]
  | succ n ih =>
    have b := (gain h k).trans (mul_le_mul_of_nonneg_left (restart hs hp) hg.le)
    have a : drives G (Fin.tail p) (Fin.tail y) := fun i => hp i.succ
    have t := ih a (tailK k)
    change energy (Fin.tail y) ≤ g*(2*L+2)*energy (Fin.tail (dist G p x y)) +
      (2*g*d)*(∑ i : Fin (n+1), ‖p i.succ‖^2) at t
    rw [split,split (dist G p x y),Fin.sum_univ_succ]
    linarith only [b,t]

theorem state_sum (hs : Stable G d L) (y : Vec (n+1)) :
    ∑ i, ‖pred G y i‖^2 ≤ L * sq y := by
  let a := fun i => d * ‖pred G y i‖^2
  have b (i : Fin n) : ‖pred G y i.castSucc‖^2 ≤
      (a i.castSucc - a i.succ) + L*(y i.castSucc)^2 := by
    have t := hs.2.2 (pred G y i.castSucc) (y i.castSucc) 0
    simp only [add_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at t
    unfold a
    rw [pred_succ]
    linarith only [t,sq_nonneg (G.C (pred G y i.castSucc))]
  have s := sum_le_sum (s := univ) (fun i _ => b i)
  rw [sum_add_distrib,telescope,← mul_sum] at s
  let j := Fin.last n
  have t := hs.2.2 (pred G y j) (y j) 0
  simp only [add_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at t
  have z : a 0 = 0 := by simp [a]
  rw [z] at s
  rw [Fin.sum_univ_castSucc,sq,Fin.sum_univ_castSucc]
  unfold a at s
  dsimp [j] at t
  linarith only [t,s,sq_nonneg (G.C (pred G y j)),
    mul_nonneg hs.1.le (sq_nonneg ‖nextState G (pred G y j) (y j)‖)]

theorem uniform (hs : Stable G d L) (hg : 0 < g) (h : ∀ m, Prefix G m g)
    {x y : Vec (n+1)} (k : K x y) :
    energy y ≤ (g*(2*L+2)+2*g*d*L*g)*energy (x - F G n y) := by
  have hd := hs.1
  have hl := hs.2.1
  have b := suffixes hs hg h (p := pred G y) (pred_succ G y) k
  have c : sq (x - F G n y) ≤ energy (x - F G n y) := by
    apply sum_le_sum
    intro i _
    exact le_mul_of_one_le_left (sq_nonneg _) (by simp)
  have s := (state_sum hs y).trans (mul_le_mul_of_nonneg_left
    ((gain h k).trans (mul_le_mul_of_nonneg_left c hg.le)) hl.le)
  refine b.trans ?_
  change g*(2*L+2)*energy (x - F G n y) + 2*g*d*(∑ i, ‖pred G y i‖^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 2*g*d)]

theorem schur_uniform [FiniteDimensional ℝ E] (hs : Schur G) (hr : Robust G) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ x y : Vec (n+1), K x y →
      energy y ≤ c * energy (x - F G n y) := by
  obtain ⟨m,d,L,st⟩ := adapted G hs
  let T := liftState G m
  obtain ⟨g,hg,h⟩ := robust_change G T hr
  have hd := st.1
  have hl := st.2.1
  refine ⟨g*(2*L+2)+2*g*d*L*g,by positivity,?_⟩
  intro n x y k
  have eq : F (changeBasis G T) n y = F G n y := by
    funext i
    change out _ (pred (changeBasis G T) y i) (y i) = out G (pred G y i) (y i)
    rw [pred_change]
    simp [out,changeBasis]
  rw [← eq]
  exact uniform st hg h k

end DiscreteIQC.Converse.Weighted
