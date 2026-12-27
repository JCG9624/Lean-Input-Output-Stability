import KYPResponse
/-! Exact delay realisation and unit-circle regularity. -/
noncomputable section
namespace DiscreteIQC.Converse.KYPLink
open OZF LMI Matrix
set_option maxHeartbeats 2000000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (G : Plant E) {n : ℕ}

abbrev Z (E : Type) (n : ℕ) := State E n × ℝ

def rx (n : ℕ) : Z E n →ₗ[ℝ] Vec (n+1) where
  toFun z := append z.1.2.1 (out G z.1.1 z.2)
  map_add' z w := by
    simp only [out,Prod.fst_add,Prod.snd_add,map_add,mul_add]
    rw [show G.C z.1.1 + G.C w.1.1 - (G.b*z.2+G.b*w.2) =
      G.C z.1.1 - G.b*z.2 + (G.C w.1.1 - G.b*w.2) by ring, append_add]
  map_smul' a z := by
    simp only [out,Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul,RingHom.id_apply]
    rw [mul_left_comm G.b,← mul_sub,append_smul]

def ry (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    Z E n →ₗ[ℝ] Vec (n+1) where
  toFun z := append z.1.2.2 z.2
  map_add' _ _ := append_add _ _ _ _
  map_smul' _ _ := append_smul _ _ _

def output (n : ℕ) : Z E n →ₗ[ℝ] (Idx (n+1) → ℝ) where
  toFun z := Sum.elim (rx G n z) (ry E n z)
  map_add' z w := by funext i;cases i <;> simp
  map_smul' a z := by funext i;cases i <;> simp

def dyn (n : ℕ) : Z E n →ₗ[ℝ] State E n where
  toFun z := (nextState G z.1.1 z.2,Fin.tail (rx G n z),Fin.tail (ry E n z))
  map_add' z w := by
    simp only [map_add,nextState,Prod.fst_add,Prod.snd_add,add_smul,Prod.mk_add_mk]
    rw [show G.A z.1.1 + G.A w.1.1 + (z.2 • G.B + w.2 • G.B) =
      G.A z.1.1 + z.2 • G.B + (G.A w.1.1 + w.2 • G.B) by abel]
    rfl
  map_smul' a z := by
    simp [nextState,smul_add,mul_smul]
    exact ⟨rfl,rfl⟩

def augA (n : ℕ) := (dyn G n).comp (LinearMap.inl ℝ (State E n) ℝ)
def augB (n : ℕ) := (dyn G n).comp (LinearMap.inr ℝ (State E n) ℝ)

theorem update (s : State E n) (u : ℝ) :
    augA G n s + augB G n u = dyn G n (s,u) := by
  change dyn G n (s,0) + dyn G n (0,u) = _
  rw [← map_add];simp

theorem taps {a b s t : ℝ} {x y : Vec n} (ω : Ω) (hz : phase ω * pair a b = 1)
    (hx : Fin.tail (append x s) = a • x - b • y)
    (hy : Fin.tail (append y t) = b • x + a • y) (i : Fin (n+1)) :
    pair (append x s i) (append y t i) = phase ω ^ IO.delays (n+1) i * pair s t := by
  induction i using Fin.reverseInduction with
  | last => simp [append,IO.delays]
  | cast i ih =>
    have eq : pair (append x s i.succ) (append y t i.succ) =
        pair a b * pair (x i) (y i) := by
      change pair (Fin.tail (append x s) i) (Fin.tail (append y t) i) = _
      rw [hx,hy]
      apply Complex.ext <;> simp [pair,add_comm]
    have ed : IO.delays (n+1) i.castSucc = IO.delays (n+1) i.succ + 1 := by
      simp [IO.delays];omega
    rw [ed,pow_succ',mul_assoc,← ih,eq,← mul_assoc,hz,one_mul]
    simp [append]

theorem taps_zero {a b : ℝ} {x y : Vec n} (ω : Ω) (hz : phase ω * pair a b = 1)
    (hx : Fin.tail (append x 0) = a • x - b • y)
    (hy : Fin.tail (append y 0) = b • x + a • y) : x = 0 ∧ y = 0 := by
  have h (i : Fin n) := taps ω hz hx hy i.castSucc
  simp only [append,Fin.snoc_castSucc,show pair 0 0 = 0 from rfl,mul_zero] at h
  exact ⟨funext fun i => congrArg Complex.re (h i),funext fun i => congrArg Complex.im (h i)⟩

variable [FiniteDimensional ℝ E]

theorem regular (hs : Schur G) (n : ℕ) : KYP.Regular (augA G n) := by
  rintro a b hab ⟨x,r,s⟩ ⟨y,p,q⟩ hx hy
  obtain ⟨ω,hω⟩ := circle a b hab
  change (nextState G x 0,Fin.tail (append r (out G x 0)),Fin.tail (append s 0)) =
    (a • x - b • y,a • r - b • p,a • s - b • q) at hx
  change (nextState G y 0,Fin.tail (append p (out G y 0)),Fin.tail (append q 0)) =
    (b • x + a • y,b • r + a • p,b • s + a • q) at hy
  simp only [Prod.mk.injEq] at hx hy
  obtain ⟨rfl,rfl⟩ := no_mode G hs hab hx.1 hy.1
  simp only [out,map_zero,mul_zero,sub_zero] at hx hy
  obtain ⟨rfl,rfl⟩ := taps_zero ω hω hx.2.1 hy.2.1
  obtain ⟨rfl,rfl⟩ := taps_zero ω hω hx.2.2 hy.2.2
  exact ⟨rfl,rfl⟩

end DiscreteIQC.Converse.KYPLink
