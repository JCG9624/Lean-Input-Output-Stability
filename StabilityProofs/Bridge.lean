import StabilityProofs.Model
import StabilityProofs.Theorem

noncomputable section
namespace Multi
open DiscreteIQC.OZF
variable {n : ℕ} {P : Plant} {C : Vec (n+1) →ₗ[ℝ] Vec (n+1)}

def repeatBlock (w : Vec (n+1)) : Sig := fun t => w ⟨t%(n+1),Nat.mod_lt _ (by omega)⟩
def block (n : ℕ) (y : Sig) : Vec (n+1) := fun i => y i.val

theorem periodic_block (w : Vec (n+1)) : Function.Periodic (repeatBlock w) (n+1) := by
  intro t
  simp [repeatBlock]

theorem block_rep (w : Vec (n+1)) : block n (repeatBlock w) = w := by
  ext i
  simp [block,repeatBlock,Nat.mod_eq_of_lt i.isLt]

def Represents (P : Plant) (C : Vec (n+1) →ₗ[ℝ] Vec (n+1)) :=
  ∀ s y : Sig, Function.Periodic s (n+1) → Function.Periodic y (n+1) →
    ((∀ t, row P s y t = 0) ↔ block n s = C (block n y))

theorem cycle_orbit (r : Regular P) (rep : Represents P C) (k : ℝ) :
    Cycle P (n+1) k ↔ Orbit C k := by
  constructor
  · rintro ⟨f,s,y,hf,ps,py,e,eq,nz⟩
    refine ⟨f,block n y,hf,?_,?_⟩
    · obtain ⟨i,j,h⟩ := varying_out r hf ps py e eq nz (by omega)
      refine ⟨⟨i%(n+1),Nat.mod_lt _ (by omega)⟩,⟨j%(n+1),Nat.mod_lt _ (by omega)⟩,?_⟩
      simpa only [block,py.map_mod_nat] using h
    · rw [← (rep s y ps py).mp eq]
      exact fun i => e i.val
  · rintro ⟨f,w,hf,⟨i,j,h⟩,samples⟩
    refine ⟨f,repeatBlock (C w),repeatBlock w,hf,periodic_block _,periodic_block _,
      fun t => samples ⟨t%(n+1),Nat.mod_lt _ (by omega)⟩,?_,?_⟩
    · apply (rep _ _ (periodic_block _) (periodic_block _)).mpr
      rw [block_rep,block_rep]
    · by_contra! z
      apply h
      rw [← block_rep w]
      simp [block,z]

theorem cycle_dual [Nonempty (Fin n)] {g a : ℝ}
    (r : Regular P) (rep : Represents P C) (hg : dc C g) (ha : 0 < a) (l : g < a) :
    ¬ Cycle P (n+1) a⁻¹ ↔ ∀ π : Order n, Dual (game C a π) := by
  rw [cycle_orbit r rep,duality hg ha l]
end Multi
