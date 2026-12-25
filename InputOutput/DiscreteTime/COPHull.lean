module
public import InputOutput.DiscreteTime.RecoveryCP
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology InnerProductSpace

section Hull
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {s : Set V} {x : V}

theorem finite_mix (hx : x ∈ convexHull ℝ s) :
    ∃ n ≤ Module.finrank ℝ V + 1, ∃ (w : Fin n → ℝ) (z : Fin n → V),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ s) ∧ ∑ i, w i • z i = x := by
  obtain ⟨ι,fi,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) _),w ∘ e,z ∘ e,
    fun i => hw _,(e.sum_comp w).trans hs,fun i => hz ⟨_,rfl⟩,?_⟩
  exact (e.sum_comp (fun i => w i • z i)).trans he

set_option linter.deprecated false in
theorem compact_hull (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let F := fun n : ℕ => fun p : stdSimplex ℝ (Fin n) × (Fin n → s) =>
    ∑ i, p.1.val i • (p.2 i).val
  have eq : convexHull ℝ s = ⋃ n ∈ range (Module.finrank ℝ V + 2), Set.range (F n) := by
    ext v
    simp only [Set.mem_iUnion,Set.mem_range,mem_range,exists_prop]
    constructor
    · intro hv
      obtain ⟨n,hn,w,z,hw,hsum,hz,he⟩ := finite_mix hv
      exact ⟨n,by omega,(⟨w,fun i => (hw i).le,hsum⟩,fun i => ⟨z i,hz i⟩),he⟩
    rintro ⟨n,_,⟨w,z⟩,rfl⟩
    exact mem_convexHull_of_exists_fintype w.val (fun i => (z i).val)
      w.property.1 w.property.2 (fun i => (z i).property) rfl
  rw [eq]
  apply Finset.isCompact_biUnion
  intro n _
  apply isCompact_range
  unfold F
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

end Hull
end DiscreteIQC.IO.Recovery
