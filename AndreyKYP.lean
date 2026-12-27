import KYPFrequency

/-! Direct KYP bridge at the same window length, followed by the
separate existential positive-storage result of Theorem 2. -/
noncomputable section
namespace DiscreteIQC.Converse.KYPLink
open OZF LMI Matrix
set_option maxHeartbeats 2400000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : Plant E) {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem unit (ω : Ω) : ∃ a b : ℝ, a^2+b^2=1 ∧ phase ω * pair a b = 1 := by
  let z := (phase ω)⁻¹
  have hz : ‖z‖ = 1 := by simp [z,phase_norm]
  refine ⟨z.re,z.im,?_,?_⟩
  · have h := congrArg (fun x : ℝ => x^2) hz
    rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at h
    simpa only [pow_two] using h
  exact mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [phase_norm];norm_num))

theorem frequency_graph [FiniteDimensional ℝ E] (hs : Schur G) (M : Block (n+1)) :
    Frequency G M ↔ KYP.StrictFDI (augA G n) (augB G n) (rate G M) := by
  rw [pointwise G hs]
  constructor
  · intro hf a b hab s t u v hx hy hn
    obtain ⟨ω,hω⟩ := circle a b hab
    rw [identify G hs M ω hω hx hy]
    have hne : pair (G.b*u) (G.b*v) ≠ 0 := by
      intro h
      rcases hn with hu|hv
      · exact hu ((mul_eq_zero.mp (show G.b*u=0 from congrArg Complex.re h)).resolve_left G.pos.ne')
      exact hv ((mul_eq_zero.mp (show G.b*v=0 from congrArg Complex.im h)).resolve_left G.pos.ne')
    exact mul_neg_of_neg_of_pos (hf ω) (pow_pos (norm_pos_iff.mpr hne) 2)
  intro hf ω
  obtain ⟨a,b,hab,hω⟩ := unit ω
  let z := KYP.response (augA G n) (augB G n) (regular G hs n) a b hab 1 0
  obtain ⟨hx,hy⟩ := (KYP.response_iff (augA G n) (augB G n) (regular G hs n)
    a b hab 1 0 z.1 z.2).mp rfl
  have h := hf a b hab _ _ 1 0 hx hy (.inl one_ne_zero)
  rw [identify G hs M ω hω hx hy] at h
  exact neg_of_mul_neg_left h (sq_nonneg _)

/-- Unrestricted symmetric storage, same matrix pencil as the normalised test. -/
def Signed (e : State E n ≃ₗ[ℝ] (ι → ℝ)) (P : Block (n+1)) :=
  ∃ X : Matrix ι ι ℝ, Xᵀ = X ∧ (slack G e X P).PosDef

theorem matrix_iff (e : State E n ≃ₗ[ℝ] (ι → ℝ)) {P : Block (n+1)} (hp : Pᵀ = P) :
    KYP.StrictLMI (augA G n) (augB G n) (P.toQuadraticForm'.comp (output G n)) ↔
      Signed G e P := by
  constructor
  · rintro ⟨V,hV⟩
    let R : QuadraticForm ℝ (ι → ℝ) := V.comp e.symm.toLinearMap
    have hr : R.toMatrix'ᵀ = R.toMatrix' := R.isSymm_toMatrix'
    refine ⟨R.toMatrix',hr,Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩⟩
    · change (slack G e R.toMatrix' P)ᴴ = _
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [slack,transpose_sub,pull_sym _ _ hr,pull_sym _ _ hp]
    intro v ne
    have hn : (now e v,input v) ≠ (0 : Z E n) := by
      intro t
      have h0 : now e v = 0 := congrArg Prod.fst t
      have h1 : input v = 0 := congrArg Prod.snd t
      have h2 : past v = 0 := by simpa [now] using h0
      apply ne
      funext i
      cases i with
      | inl j => exact congrFun h2 j
      | inr j => cases j;exact h1
    have h := hV _ _ hn
    rw [update,QuadraticMap.comp_apply,evalQ] at h
    rw [star_trivial,slack,Matrix.sub_mulVec,Matrix.sub_mulVec,dotProduct_sub,dotProduct_sub,
      pull_eval,pull_eval,pull_eval,form_eval,form_eval]
    have fx : R (forward G e v) = V (dyn G n (now e v,input v)) := by
      change V (e.symm (e (dyn G n (now e v,input v)))) = _
      rw [e.symm_apply_apply]
    rw [fx]
    change 0 < V (now e v) - V (dyn G n (now e v,input v)) -
      output G n (now e v,input v) ⬝ᵥ (P *ᵥ output G n (now e v,input v))
    linarith only [h]
  rintro ⟨X,_,hl⟩
  refine ⟨valueX e X,fun s u hn => ?_⟩
  have nz : (s,u,0) ≠ (0 : Data E n) := by
    intro t
    exact hn (congrArg (fun z : Data E n => (z.1,z.2.1)) t)
  have h := nominal G e hl (s,u,0) nz (by simp)
  have ex : xx G (s,u,0) = rx G n (s,u) := by simp [xx,rx]
  unfold balance afterStep LMI.read at h
  rw [ex] at h
  rw [update,QuadraticMap.comp_apply]
  change valueX e X (dyn G n (s,u)) - valueX e X s + P.toQuadraticForm' (output G n (s,u)) < 0 at h
  linarith only [h]

variable [FiniteDimensional ℝ E]

/-- Strict KYP with the same delay length and a specified multiplier. -/
theorem fixed_kyp (hs : Schur G) (e : State E n ≃ₗ[ℝ] (ι → ℝ))
    {M : Block (n+1)} (hm : Mᵀ = M) :
    Frequency G M ↔ Signed G e (converted G M) :=
  (frequency_graph G hs M).trans
    ((KYP.strict_kyp _ _ _ (regular G hs n)).trans
      (matrix_iff G e (pull_sym _ _ hm)))

theorem window_iff (hs : Schur G) (e : State E n ≃ₗ[ℝ] (ι → ℝ)) :
    (∃ M : Block (n+1), Mᵀ = M ∧ Certificate M ∧ Frequency G M) ↔
    (∃ P : Block (n+1), Pᵀ = P ∧ Certificate P ∧ Signed G e P) := by
  constructor
  · rintro ⟨M,hm,hc,hf⟩
    exact ⟨converted G M,pull_sym _ _ hm,cop_change G.pos one_pos hc,(fixed_kyp G hs e hm).mp hf⟩
  rintro ⟨P,hp,hc,hx⟩
  have hm := pull_sym (swapScale (n+1) 1 G.b⁻¹) P hp
  refine ⟨_,hm,cop_change one_pos (inv_pos.mpr G.pos) hc,(fixed_kyp G hs e hm).mpr ?_⟩
  rw [back];exact hx

def SignedTest : Prop := ∃ n : ℕ, ∃ e : State E n ≃ₗ[ℝ] (Coordinates E n → ℝ),
  ∃ P : Block (n+1), Pᵀ = P ∧ Certificate P ∧ Signed G e P

theorem frequency_iff_signed (hs : Schur G) : IO.Test (scaled G) ↔ SignedTest G := by
  constructor
  · rintro ⟨N,hN,M,hm,hc,hf⟩
    cases N with
    | zero => omega
    | succ n =>
      let e : State E n ≃ₗ[ℝ] (Coordinates E n → ℝ) := LinearEquiv.ofFinrankEq _ _
        (by simp [Coordinates,State,Vec,Module.finrank_prod,Nat.add_assoc])
      exact ⟨n,e,(window_iff G hs e).mp ⟨M,hm,hc,hf⟩⟩
  rintro ⟨n,e,h⟩
  exact ⟨n+1,Nat.succ_pos _,(window_iff G hs e).mpr h⟩

/-- Positivity is an existential upgrade via uniform gain. Only the
frequency-to-signed step preserves the given multiplier and window. -/
theorem theorem2_kyp (hs : Schur G) :
    (IO.Test (scaled G) ↔ SignedTest G) ∧
    (SignedTest G ↔ IO.Physical (impulse G) G.b⁻¹) ∧
    (SignedTest G ↔ Robust G) ∧
    (SignedTest G ↔ LMI.Test G false) ∧ (SignedTest G ↔ LMI.Test G true) := by
  have f := frequency_iff_signed G hs
  have p := f.symm.trans (theorem2 G hs).2.1.symm
  have r := p.trans (theorem2 G hs).1
  exact ⟨f,p,r,r.trans (andrey_iff G hs false),r.trans (andrey_iff G hs true)⟩

end DiscreteIQC.Converse.KYPLink
