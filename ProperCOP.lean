import DirectTerm
import EnergyBridge

/-! A direct link from absolute stability of the proper scalar loop to
the existing strictly proper COP test. The impulse response h denotes H₀.
The normalised plant in the test is k/(1-kD) times H₀. -/
noncomputable section
namespace DiscreteIQC.DirectTerm
open DiscreteIQC.IO OZF

variable {h : Sig} {k D : ℝ}

theorem zero_response (hz : h 0 = 0) (hk : 0 < k) (T : Sig → Sig) :
    T ∈ responses h 0 k ↔ ∃ f, ClassK k f ∧ T = memory f ∘ solve h f 1 := by
  have e (f : ℝ → ℝ) (d : Sig) : equation h 0 f (solve h f 1 d) = d := by
    apply (equation_iff _ _ _).mpr
    intro t
    simpa using solve_eq h hz f 1 d t
  constructor
  · rintro ⟨f,hf,ht⟩
    refine ⟨f,hf,?_⟩
    funext d
    obtain ⟨v,hv,hy⟩ := ht d
    have eq := (unique h hz hk (D:=0) (by simp) hf d).unique hv (e f d)
    rw [hy,eq]
    rfl
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,hf,fun d => ⟨_,e f d,rfl⟩⟩

theorem zero_iff (hz : h 0 = 0) (hh : Summable fun j => ‖h j‖) (hk : 0 < k) :
    Absolute h 0 k ↔ Physical h k := by
  rw [← Peak.scalar_energy_iff_gain hk hz hh]
  constructor
  · intro ha f hf hm d hd
    exact ha _ ((zero_response hz hk _).mpr ⟨f,⟨hf,hm⟩,rfl⟩) d hd
  · intro ha T ht d hd
    obtain ⟨f,hf,rfl⟩ := (zero_response hz hk T).mp ht
    exact ha f hf.1 hf.2 d hd

theorem proper_iff_cop (hz : h 0 = 0) (hh : Summable fun j => ‖h j‖)
    (hk : 0 < k) (hd : 0 < 1-k*D) :
    Absolute h D k ↔ Test (newK k D • h) :=
  (elimination h hz hk hd).2.2.1.trans
    ((zero_iff hz hh (div_pos hk hd)).trans (physical_iff h (div_pos hk hd) hz hh))

lemma prefix_energy (s : Sig) (N : ℕ) :
    en (energy ℝ) s N = IO.sq (fun i : Fin N => s i.val) := by
  rw [en_eq_sum, ← Fin.sum_univ_eq_sum_range]
  simp [IO.sq,Real.norm_eq_abs]

theorem zero_bound (hk : 0 < k) (hp : Physical h k) :
    ∃ γ, 0 < γ ∧ γ ∈ gainBounds h 0 k := by
  obtain ⟨g,hg,hs⟩ := hp
  refine ⟨Real.sqrt g,Real.sqrt_pos.2 hg,Real.sqrt_nonneg g,?_⟩
  rintro T ⟨f,hf,ht⟩
  rw [Real.sq_sqrt hg.le]
  refine ⟨hg.le,fun d n => ?_⟩
  obtain ⟨v,hv,hy⟩ := ht d
  let s := fun i : Fin n => v i.val
  have r : s - sectionMap h n (f ∘ s) = fun i : Fin n => d i.val := by
    funext i
    change v i.val - sectionMap h n (fun j => memory f v j.val) i = _
    rw [← sections h n (memory f v) i]
    simpa [equation,shift] using congrFun hv i.val
  have q := hs n f ((slope_iff hk).mp hf) s
  rw [r] at q
  rw [hy,prefix_energy,prefix_energy]
  exact q

def IndividualGain (h : Sig) (D k : ℝ) :=
  ∀ T ∈ responses h D k, ∃ γ : ℝ, 0 < γ ∧ GainSq T (γ^2)

/-- All three stability notions, including arbitrary well-posed direct terms. -/
theorem stability_cycle (hz : h 0 = 0) (hh : Summable fun j => ‖h j‖)
    (hk : 0 < k) (hd : 0 < 1-k*D) :
    (Absolute h D k → ∃ γ, 0 < γ ∧ γ ∈ gainBounds h D k) ∧
    ((∃ γ, 0 < γ ∧ γ ∈ gainBounds h D k) → IndividualGain h D k) ∧
    (IndividualGain h D k → Absolute h D k) := by
  refine ⟨?_,?_,?_⟩
  · intro ha
    rw [same_bounds h hk hd]
    exact zero_bound (div_pos hk hd) ((zero_iff hz hh (div_pos hk hd)).mp
      ((elimination h hz hk hd).2.2.1.mp ha))
  · rintro ⟨γ,hγ,hg⟩ T ht
    exact ⟨γ,hγ,hg.2 T ht⟩
  · intro hu T ht d he
    obtain ⟨γ,_,hg⟩ := hu T ht
    exact hg.maps_finite he

end DiscreteIQC.DirectTerm
