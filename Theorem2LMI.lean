import LMISufficiency

/-! Theorem 2. State-space equivalences for a finite-dimensional Schur realisation. -/
noncomputable section
namespace DiscreteIQC.Converse.LMI
open Matrix OZF
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (G : Plant E)

abbrev Coordinates (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :=
  Fin (Module.finrank ℝ E + n + n)

/-- The paper uses N = n+1. Only the exact anchored COP cone occurs here. -/
def Test (strict : Bool) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ e : State E n ≃ₗ[ℝ] (Coordinates E n → ℝ),
    ∃ (X : Matrix (Coordinates E n) (Coordinates E n) ℝ) (P : Block (n+1)),
      (if strict then X.PosDef else X.PosSemidef) ∧ X.trace = 1 ∧
      Pᵀ = P ∧ Certificate P ∧ (slack G e X P).PosDef

theorem andrey_iff (hs : Schur G) (strict : Bool) : Robust G ↔ Test G strict := by
  constructor
  · intro h
    obtain ⟨n,hn,e,X,P,hx,ht,hp,hc,hl⟩ := andrey_necessity G hs h
    refine ⟨n,hn,e,X,P,?_,ht,hp,hc,hl⟩
    split
    · exact hx
    · exact hx.posSemidef
  · rintro ⟨n,_,e,X,P,hx,_,hp,hc,hl⟩
    apply andrey_sufficiency G e hp hc _ hl
    split at hx
    · exact hx.posSemidef
    · exact hx

theorem theorem2_state_space (hs : Schur G) :
    (Robust G ↔ Test G false) ∧ (Robust G ↔ Test G true) :=
  ⟨andrey_iff G hs false,andrey_iff G hs true⟩

end DiscreteIQC.Converse.LMI
