import StrictStorage

/-! Matrix version of the delay-filter LMI. State coordinates may be chosen
arbitrarily. The extra input coordinate is indexed by Unit. -/
noncomputable section
namespace DiscreteIQC.Converse.LMI
open OZF Matrix
set_option maxHeartbeats 1800000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Joint (ι : Type) := ι ⊕ Unit

def past : (Joint ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun z i := z (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def input : (Joint ι → ℝ) →ₗ[ℝ] ℝ where
  toFun z := z (.inr ())
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (G : Plant E) (e : State E n ≃ₗ[ℝ] (ι → ℝ))

def now (z : Joint ι → ℝ) := e.symm (past z)
def windowX (z : Joint ι → ℝ) := append (now e z).2.1 (out G (now e z).1 (input z))
def windowY (z : Joint ι → ℝ) := append (now e z).2.2 (input z)

theorem append_add (x y : Vec n) (a b : ℝ) :
    append (x+y) (a+b) = append x a + append y b := by
  funext i; cases i using Fin.lastCases <;> simp [append]

theorem append_smul (x : Vec n) (a b : ℝ) :
    append (a • x) (a*b) = a • append x b := by
  funext i; cases i using Fin.lastCases <;> simp [append]

def xMap : (Joint ι → ℝ) →ₗ[ℝ] Vec (n+1) where
  toFun := windowX G e
  map_add' z w := by
    simp only [windowX,now,map_add,Prod.fst_add,Prod.snd_add,out,mul_add]
    rw [show G.C (e.symm (past z)).1 + G.C (e.symm (past w)).1 -
      (G.b * input z + G.b * input w) =
      (G.C (e.symm (past z)).1 - G.b * input z) +
      (G.C (e.symm (past w)).1 - G.b * input w) by ring, append_add]
  map_smul' a z := by
    simp only [windowX,now,map_smul,Prod.smul_fst,Prod.smul_snd,out,smul_eq_mul,
      RingHom.id_apply]
    rw [mul_left_comm G.b,← mul_sub,append_smul]

def yMap : (Joint ι → ℝ) →ₗ[ℝ] Vec (n+1) where
  toFun := windowY e
  map_add' z w := by simp [windowY,now,append_add]
  map_smul' a z := by simp [windowY,now,append_smul]

def forward : (Joint ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun z := e (nextState G (now e z).1 (input z),Fin.tail (xMap G e z),Fin.tail (yMap e z))
  map_add' z w := by
    rw [← map_add]
    simp only [now,map_add,nextState,Prod.fst_add,add_smul,Prod.mk_add_mk]
    congr 2
    · abel
  map_smul' a z := by
    rw [← map_smul]
    simp [now,nextState,smul_add,mul_smul]
    exact ⟨rfl,rfl⟩

def readout : (Joint ι → ℝ) →ₗ[ℝ] (Idx (n+1) → ℝ) where
  toFun z := Sum.elim (xMap G e z) (yMap e z)
  map_add' z w := by funext i; cases i <;> simp
  map_smul' a z := by funext i; cases i <;> simp

def pull {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    (A : (τ → ℝ) →ₗ[ℝ] (κ → ℝ)) (Q : Matrix κ κ ℝ) :=
  (LinearMap.toMatrix' A)ᵀ * Q * LinearMap.toMatrix' A

/-- Negative of the usual dissipation pencil:
[I 0]' X [I 0] - [A B]' X [A B] - [C D]' P [C D]. -/
def slack (X : Matrix ι ι ℝ) (P : Block (n+1)) :=
  pull past X - pull (forward G e) X - pull (readout G e) P

theorem pull_eval {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    (A : (τ → ℝ) →ₗ[ℝ] (κ → ℝ)) (Q : Matrix κ κ ℝ) (v : τ → ℝ) :
    v ⬝ᵥ (pull A Q *ᵥ v) = A v ⬝ᵥ (Q *ᵥ A v) := by
  rw [pull,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,
    LinearMap.toMatrix'_mulVec]

theorem form_eval (Q : QuadraticForm ℝ (ι → ℝ)) (v : ι → ℝ) :
    v ⬝ᵥ (Q.toMatrix' *ᵥ v) = Q v := by
  rw [← Matrix.toLinearMap₂'_apply',QuadraticForm.toMatrix']
  exact (congrArg (fun B : LinearMap.BilinForm ℝ (ι → ℝ) => B v v)
    ((LinearMap.toMatrix₂' ℝ).left_inv (Q.associatedHom ℝ))).trans
    (QuadraticMap.associated_eq_self_apply ℝ Q v)

theorem pull_sym {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    (A : (τ → ℝ) →ₗ[ℝ] (κ → ℝ)) (Q : Matrix κ κ ℝ) (hQ : Qᵀ = Q) :
    (pull A Q)ᵀ = pull A Q := by
  simp only [pull,transpose_mul,transpose_transpose,hQ,Matrix.mul_assoc]

theorem matrix_of_strict {M : Block (n+1)} (hs : Mᵀ = M) (st : StrictStorage G M) :
    ∃ X : Matrix ι ι ℝ, X.PosDef ∧ (slack G e X M).PosDef := by
  obtain ⟨V,hv,step⟩ := st
  let Q : QuadraticForm ℝ (ι → ℝ) := V.comp e.symm.toLinearMap
  have hq : Q.PosDef := fun v ne => hv _ (by simpa using ne : e.symm v ≠ 0)
  refine ⟨Q.toMatrix',QuadraticForm.posDef_toMatrix' hq,Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩⟩
  · have hx : Q.toMatrix'ᵀ = Q.toMatrix' := Q.isSymm_toMatrix'
    change (slack G e Q.toMatrix' M)ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [slack,transpose_sub,pull_sym _ _ hx,pull_sym _ _ hs]
  · intro v ne
    have nz : now e v ≠ 0 ∨ input v ≠ 0 := by
      by_contra! h
      have z : past v = 0 := by simpa [now] using h.1
      apply ne
      funext i
      cases i with
      | inl j => exact congrFun z j
      | inr j => cases j; exact h.2
    have t := step (now e v).1 (now e v).2.1 (now e v).2.2 (input v) nz
    rw [star_trivial,slack,Matrix.sub_mulVec,Matrix.sub_mulVec,dotProduct_sub,dotProduct_sub,
      pull_eval,pull_eval,pull_eval,form_eval,form_eval]
    let w : State E n :=
      (nextState G (now e v).1 (input v),Fin.tail (windowX G e v),Fin.tail (windowY e v))
    have f : Q (forward G e v) = V w := by
      change V (e.symm (e w)) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [f]
    change 0 < V (now e v) - V w - full M (windowX G e v) (windowY e v)
    change V w - V (now e v) + full M (windowX G e v) (windowY e v) < 0 at t
    linarith only [t]

theorem normalized [Nonempty ι] {M : Block (n+1)} (hs : Mᵀ = M) (hc : Certificate M)
    (st : StrictStorage G M) :
    ∃ (X : Matrix ι ι ℝ) (P : Block (n+1)), X.PosDef ∧ X.trace = 1 ∧
      Pᵀ = P ∧ Certificate P ∧ (slack G e X P).PosDef := by
  obtain ⟨X,hx,hb⟩ := matrix_of_strict G e hs st
  let r := X.trace⁻¹
  have hr : 0 < r := inv_pos.mpr hx.trace_pos
  refine ⟨r • X,r • M,hx.smul hr,?_,?_,?_,?_⟩
  · rw [trace_smul,smul_eq_mul]; exact inv_mul_cancel₀ hx.trace_pos.ne'
  · rw [transpose_smul,hs]
  · intro σ z hz
    rw [Matrix.mul_smul,Matrix.smul_mul,quad,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact mul_nonneg hr.le (hc σ z hz)
  · simpa only [slack,pull,Matrix.mul_smul,Matrix.smul_mul,smul_sub] using hb.smul hr

theorem andrey_necessity [FiniteDimensional ℝ E] (hs : Schur G) (hr : Robust G) :
    ∃ n : ℕ, 0 < n ∧ ∃ e : State E n ≃ₗ[ℝ] (Fin (Module.finrank ℝ E + n + n) → ℝ),
    ∃ (X : Matrix (Fin (Module.finrank ℝ E + n + n)) (Fin (Module.finrank ℝ E + n + n)) ℝ)
      (P : Block (n+1)), X.PosDef ∧ X.trace = 1 ∧
      Pᵀ = P ∧ Certificate P ∧ (slack G e X P).PosDef := by
  obtain ⟨n,hn,M,hm,hc,st⟩ := strict_necessity hs hr
  let : NeZero (Module.finrank ℝ E + n + n) := ⟨by omega⟩
  let e : State E n ≃ₗ[ℝ] (Fin (Module.finrank ℝ E + n + n) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [State,Vec,Module.finrank_prod,Nat.add_assoc])
  exact ⟨n,hn,e,normalized G e hm hc st⟩

end DiscreteIQC.Converse.LMI
