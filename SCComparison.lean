import SCPlant
noncomputable section
namespace Multi.SC
open Real DiscreteIQC DiscreteIQC.OZF DiscreteIQC.IO DiscreteIQC.IO.Periodic
open Explicit
variable {n : ℕ} {h : ℕ → ℝ} {α : ℝ}

def score (h : ℕ → ℝ) {p : ℕ} (m : Fin p) :=
  (response h (Grid.grid m)).re - |(response h (Grid.grid m)).im| * cot (step p)

theorem common_iff {v x : Vec (n+1)} :
    Common v x ↔ ∀ i j, 0 ≤ (v i-v j)*(x i-x j) := by
  unfold Common
  simp only [mul_nonneg_iff,sub_nonneg,sub_nonpos]
  exact forall_congr' fun _ => forall_congr' fun _ => or_comm

variable {m : Fin (n+1)}
theorem order_iff (hh : Summable fun j => ‖h j‖) (hm : m.val.Coprime (n+1)) (δ α : ℝ) :
    Common (wave m δ) (residual (circ h hh (n+1)) α (wave m δ)) ↔
      Ordered (step (n+1)) ((response h (Grid.grid m)).re-α)
        (response h (Grid.grid m)).im δ := by
  rw [common_iff,response_formula,← finiteOrder hm]
  rfl

theorem sharp (hh : Summable fun j => ‖h j‖) (hp : 3 ≤ n+1)
    (hm : m.val.Coprime (n+1)) (α : ℝ) :
    (∃ δ, Common (wave m δ) (residual (circ h hh (n+1)) α (wave m δ))) ↔
      α ≤ score h m := by
  obtain ⟨l,u,e⟩ := spacing hp
  unfold score
  constructor
  · rintro ⟨δ,o⟩
    have z := necessary l u ((order_iff hh hm δ α).mp o)
    linarith
  intro ha
  exact ⟨0,(order_iff hh hm 0 α).mpr (sufficient l u e (by linarith))⟩

theorem recover (hh : Summable fun j => ‖h j‖) (hp : 3 ≤ n+1)
    (hm : m.val.Coprime (n+1)) (ha : 0 < α) (hb : α ≤ score h m)
    (dc_lt : (∑' j, h j) < α) :
    let C := circ h hh (n+1)
    let g := ∑' j, h j
    let v := wave m 0
    let y := output C α g v
    let f := phi C α g v
    Vary y ∧ Recovered α (C y) y f ∧ Unbounded h f ∧
      Grid.Supported (α⁻¹ • h) (n+1) (n+1) := by
  intro C g v y f
  obtain ⟨l,u,e⟩ := spacing hp
  have o : Common v (residual C α v) := by
    unfold score at hb
    exact (order_iff hh hm 0 α).mpr (sufficient l u e (by linarith))
  have vy : Vary y := by
    obtain ⟨i,j,t⟩ := varying hp hm
    refine ⟨i,j,?_⟩
    unfold y output
    rw [moved_at,moved_at]
    exact fun eq => t (by unfold v at eq; linarith)
  have recov : Recovered α (C y) y f :=
    interpolate ha ((graph_iff_interval (dc_circ hh) ha dc_lt o _).mpr
      (midpoint (sub_pos.mpr dc_lt) o))
  refine ⟨vy,recov,fixed_failure hh vy recov.samples,?_⟩
  apply (Grid.theorem6 hh (inv_pos.mpr ha)).mpr
  obtain ⟨z,b⟩ := recov.admissible
  refine ⟨f,y,⟨z,fun i j hij => ⟨sub_nonneg.mpr (b i j hij).1,(b i j hij).2⟩⟩,
    (Grid.positive_sq y).mpr ?_,recov.samples⟩
  obtain ⟨i,j,t⟩ := vy
  exact fun eq => t ((congrFun eq i).trans (congrFun eq j).symm)
end Multi.SC
