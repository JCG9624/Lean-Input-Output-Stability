import LiftCycle
/-! FIR lag sums and the cone of anchored symbols at a fixed length. -/
noncomputable section
namespace LiftCOP.FIR
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.OZF Finset
open scoped ComplexConjugate
variable {n : ℕ} {m u : Ω → ℂ}

/-- Usual unnormalised FIR cone. Repeated integer lags are allowed.
The lag zero contributes the zero function, independently of the constant. -/
def Usual (m : Ω → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : ℝ) (a : I → ℝ) (j : I → ℤ),
    0 ≤ c ∧ (∀ i, 0 ≤ a i) ∧
    ∀ ω, m ω = (c : ℂ) + ∑ i, (a i : ℂ) * lag (j i) ω

def Anchored (n : ℕ) (m : Ω → ℂ) : Prop :=
  ∃ a : Perm n → ℝ, (∀ σ, 0 ≤ a σ) ∧ ∀ ω, symbol (delays n) (mix a) ω = m ω

theorem ofDHD {M : Mat n} (h : DHD M) : Usual (symbol (delays n) M) := by
  let a := fun p : Fin n × Fin n => if p.1 = p.2 then 0 else -M p.1 p.2
  refine ⟨Fin n × Fin n,inferInstance,∑ i, ∑ j, M i j,a,
    fun p => (p.2.val : ℤ)-p.1.val,sum_nonneg (fun i _ => h.2.1 i),?_,?_⟩
  · intro p
    unfold a
    split
    · exact le_rfl
    · exact neg_nonneg.mpr (h.1 _ _ (by assumption))
  intro ω
  rw [symbol_eq,Fintype.sum_prod_type]
  simp only [Complex.ofReal_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : i = j
  · subst j; simp [lag,tone]
  · simp [a,e,lag]; ring

theorem anchored_usual (h : Anchored n m) : Usual m := by
  obtain ⟨a,ha,e⟩ := h
  rw [← funext e]
  exact ofDHD (mixDHD ha)

theorem mixed (a : Perm n → ℝ) (ω : Ω) :
    symbol (delays n) (mix a) ω =
    ∑ σ, (a σ : ℂ) * symbol (delays n) (atom σ) ω := by
  simp only [symbol_eq,mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (f:=fun σ i => ∑ j, (a σ : ℂ) * _)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem single_atom (σ : Perm n) : Anchored n (symbol (delays n) (atom σ)) := by
  refine ⟨fun τ => if τ = σ then 1 else 0,fun τ => by dsimp only; split <;> simp,?_⟩
  intro ω
  rw [mixed]
  simp [apply_ite Complex.ofReal,ite_mul]

theorem constant (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    Anchored n (fun _ => (c : ℂ)) := by
  let i : Fin n := ⟨0,hn⟩
  refine ⟨fun τ => if τ = Equiv.swap 0 i.succ then c else 0,
    fun τ => by dsimp only; split <;> simp [hc],?_⟩
  intro ω
  rw [mixed]
  simp [apply_ite Complex.ofReal,ite_mul,start]

theorem plus (a : Anchored n m) (b : Anchored n u) :
    Anchored n (fun ω => m ω + u ω) := by
  obtain ⟨p,hp,ep⟩ := a
  obtain ⟨q,hq,eq⟩ := b
  refine ⟨fun σ => p σ + q σ,fun σ => add_nonneg (hp σ) (hq σ),fun ω => ?_⟩
  dsimp only
  rw [← ep,← eq]
  simp only [mixed,Complex.ofReal_add,add_mul,sum_add_distrib]

theorem scale (h : Anchored n m) {c : ℝ} (hc : 0 ≤ c) :
    Anchored n (fun ω => (c : ℂ) * m ω) := by
  obtain ⟨p,hp,ep⟩ := h
  refine ⟨fun σ => c * p σ,fun σ => mul_nonneg hc (hp σ),fun ω => ?_⟩
  dsimp only
  rw [← ep]
  simp only [mixed,Complex.ofReal_mul,mul_assoc,mul_sum]

theorem add_all {I : Type} [Fintype I] (v : I → Ω → ℂ)
    (h : ∀ i, Anchored n (v i)) : Anchored n (fun ω => ∑ i, v i ω) := by
  choose a ha e using h
  refine ⟨fun σ => ∑ i, a i σ,fun σ => sum_nonneg (fun i _ => ha i σ),fun ω => ?_⟩
  simp only [mixed,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mixed,e]

end LiftCOP.FIR
