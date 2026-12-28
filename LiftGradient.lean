import LiftDescent
noncomputable section
namespace LiftCOP
open DiscreteIQC DiscreteIQC.OZF
open scoped Gradient
variable {d : ℕ} {k : ℝ} {f : MapD d} {h : ℕ → ℝ}

theorem transformed_iff (hk : 0 < k) :
    Transformed k f ↔ ∃ F, SmoothConvex k F (eu f) := by
  rw [potential_iff]
  exact exists_congr fun _ => ⟨smooth_of_weight hk, weight_of_smooth hk⟩

theorem gradient_iff (hk : 0 < k) :
    Transformed k f ↔ ∃ F : E d → ℝ, ConvexOn ℝ Set.univ F ∧ Differentiable ℝ F ∧
      LipschitzWith k.toNNReal (∇ F) ∧ ∇ F = eu f := by
  rw [transformed_iff hk]
  constructor
  · rintro ⟨F,c,a,l⟩
    exact ⟨F,c,fun x => (a x).differentiableAt,by rw [gradient_eq a]; exact l,gradient_eq a⟩
  rintro ⟨F,c,a,l,e⟩
  rw [← e]
  exact ⟨F,c,fun x => (a x).hasGradientAt,l⟩

theorem allowed_iff_gradient (hk : 0 < k) :
    Dim.Allowed k⁻¹ f ↔ ∃ F : E d → ℝ, ConvexOn ℝ Set.univ F ∧ Differentiable ℝ F ∧
      LipschitzWith k.toNNReal (∇ F) ∧ ∇ F 0 = 0 ∧ ∇ F = eu f := by
  change (f 0 = 0 ∧ Transformed k f) ↔ _
  rw [gradient_iff hk]
  constructor
  · rintro ⟨z,F,c,a,l,e⟩
    refine ⟨F,c,a,l,?_,e⟩
    rw [e]
    change WithLp.toLp 2 (f 0) = _
    rw [z]
    rfl
  rintro ⟨F,c,a,l,z,e⟩
  rw [e] at z
  exact ⟨congrArg (fun x : E d => x.ofLp) z,F,c,a,l,e⟩

def GradientGain (h : ℕ → ℝ) (k : ℝ) (D : Set ℕ) :=
  ∃ g : ℝ, 0 < g ∧ ∀ d ∈ D, ∀ F : E d → ℝ, ConvexOn ℝ Set.univ F →
    Differentiable ℝ F → LipschitzWith k.toNNReal (∇ F) → ∇ F 0 = 0 →
    ∀ s : Signal (E d), ∀ T : ℕ,
    en (energy (E d)) ((∇ F) ∘ s) T ≤ g * en (energy (E d)) (s - plant h ((∇ F) ∘ s)) T

theorem gain_iff_gradient (hk : 0 < k) (D : Set ℕ) :
    PhysicalGain h k D ↔ GradientGain h k D := by
  constructor
  · rintro ⟨g,hg,b⟩
    refine ⟨g,hg,?_⟩
    intro r hr F c a l z s T
    let u : MapD r := fun x => (∇ F (WithLp.toLp 2 x)).ofLp
    exact b r hr u ((allowed_iff_gradient hk).mpr ⟨F,c,a,l,z,rfl⟩) s T
  rintro ⟨g,hg,b⟩
  refine ⟨g,hg,?_⟩
  intro r hr u hu s T
  obtain ⟨F,c,a,l,z,e⟩ := (allowed_iff_gradient hk).mp hu
  have p := b r hr F c a l z s T
  rw [e] at p
  exact p

theorem fixed_gradient_iff (d : ℕ) (hk : 0 < k) (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖) :
    GradientGain h k {d} ↔ ∃ n : ℕ, 0 < n ∧ ∃ M : Block n, M.transpose = M ∧
      Cone M d ∧ Strict (k • h) M :=
  (gain_iff_gradient hk _).symm.trans (fixed_iff d hk h0 hh)

theorem lifted_gradient_iff (hk : 0 < k) (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖) :
    GradientGain h k Set.univ ↔ OZFtest (k • h) :=
  (gain_iff_gradient hk _).symm.trans (lifted_iff hk h0 hh)

end LiftCOP
