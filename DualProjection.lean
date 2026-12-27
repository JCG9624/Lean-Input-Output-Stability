import StabilityProofs.Theorem6

/-! Projection of scalar CP witnesses. The last M chronological samples
have precisely the delay labels of a fresh length-M window. -/
noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset
open scoped InnerProductSpace
variable {M N : ℕ} {h : Sig}

def suffixIndex (le : M ≤ N) (i : Fin M) : Fin N :=
  ⟨N-M+i.val, by omega⟩

theorem suffix_delay (le : M ≤ N) (i : Fin M) :
    delays N (suffixIndex le i) = delays M i := by
  simp only [delays,suffixIndex]
  omega

theorem suffix_graph (le : M ≤ N) {y x : Vec N} (g : K y x) :
    K (y ∘ suffixIndex le) (x ∘ suffixIndex le) := by
  let f : Fin (M+1) → Fin (N+1) := Fin.cases 0 (fun i => (suffixIndex le i).succ)
  have e (v : Vec N) (i : Fin (M+1)) :
      anchor (v ∘ suffixIndex le) i = anchor v (f i) := by
    cases i using Fin.cases <;> simp [f]
  intro i j
  simp only [e]
  exact g (f i) (f j)

def channels (le : M ≤ N) : Idx M → Idx N :=
  Sum.map (suffixIndex le) (suffixIndex le)

theorem suffix_wave (le : M ≤ N) (ω : Ω) (i : Idx M) :
    wave h N ω (channels le i) = wave h M ω i := by
  cases i <;> simp [wave,freqWindow,channels,suffix_delay]

/-- Matrix units recover individual moment entries without any
symmetry convention or assumption on the support. -/
theorem Dual.entry (d : Dual h N) (i j : Idx N) :
    (∑ a, ⟪Sum.elim (d.y a) (d.x a) i, Sum.elim (d.y a) (d.x a) j⟫_ℝ) =
    ∑ b, d.weight b * ⟪wave h N (d.freq b) i,wave h N (d.freq b) j⟫_ℝ := by
  let E : Block N := Matrix.of fun u v =>
    if u=i then (if v=j then (1:ℝ) else 0) else 0
  simpa [full,quad_sum,E,ite_mul,density,wave] using d.moment E

theorem Dual.suffix_entry (d : Dual h N) (le : M ≤ N) (i j : Idx M) :
    (∑ a, ⟪Sum.elim (d.y a ∘ suffixIndex le) (d.x a ∘ suffixIndex le) i,
      Sum.elim (d.y a ∘ suffixIndex le) (d.x a ∘ suffixIndex le) j⟫_ℝ) =
    ∑ b, d.weight b * ⟪wave h M (d.freq b) i,wave h M (d.freq b) j⟫_ℝ := by
  have e := d.entry (channels le i) (channels le j)
  simp only [suffix_wave] at e
  cases i <;> cases j <;> exact e

theorem sum_contract {A : Type} [Fintype A] (B : Block M) (w : A → ℝ)
    (F : A → Idx M → Idx M → ℝ) :
    (∑ a, w a * ∑ i, ∑ j, B i j * F a i j) =
      ∑ i, ∑ j, B i j * ∑ a, w a * F a i j := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_left_comm]

def Dual.shorten (d : Dual h N) (le : M ≤ N) : Dual h M where
  atoms := d.atoms
  y a := d.y a ∘ suffixIndex le
  x a := d.x a ∘ suffixIndex le
  graph a := suffix_graph le (d.graph a)
  bands := d.bands
  freq := d.freq
  weight := d.weight
  pos := d.pos
  prob := d.prob
  moment B := by
    have e := sum_contract B (fun _ : Fin d.atoms => (1:ℝ))
      (fun a i j => ⟪Sum.elim (d.y a ∘ suffixIndex le) (d.x a ∘ suffixIndex le) i,
        Sum.elim (d.y a ∘ suffixIndex le) (d.x a ∘ suffixIndex le) j⟫_ℝ)
    simp only [one_mul, d.suffix_entry le] at e
    simp only [full,quad_sum,density]
    exact e.trans (sum_contract B d.weight
      (fun b i j => ⟪wave h M (d.freq b) i,wave h M (d.freq b) j⟫_ℝ)).symm

/-- Reconstruct nonnegative gaps after restriction. The new order is
allowed to change, while the underlying spectral data stay unchanged. -/
def Dual.encodeCP (d : Dual h N) : CPDual h N := by
  let σ := fun j => (common (d.graph j)).choose
  let u := fun j => Sum.elim (gaps (σ j) (d.y j)) (gaps (σ j) (d.x j))
  refine ⟨d.atoms,σ,u,?_,d.bands,d.freq,d.weight,d.pos,d.prob,?_⟩
  · intro j i
    obtain ⟨p,q⟩ := (common (d.graph j)).choose_spec
    cases i with
    | inl k => exact sub_nonneg.mpr (p k.castSucc_lt_succ.le)
    | inr k => exact sub_nonneg.mpr (q k.castSucc_lt_succ.le)
  intro M
  rw [← d.moment]
  apply sum_congr rfl
  intro j _
  rw [OZF.congruence]
  change full M (OZF.lift (σ j) (gaps (σ j) (d.y j)))
    (OZF.lift (σ j) (gaps (σ j) (d.x j))) = _
  rw [reconstruct,reconstruct]

end DiscreteIQC.IO.Recovery
