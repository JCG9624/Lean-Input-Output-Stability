import StabilityProofs.Peak.Criterion
noncomputable section
namespace Peak
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset Filter
open scoped Topology
set_option maxHeartbeats 1500000
variable {h s y : Sig}
/-- Reverse order. Coordinate zero is the terminal sample.
The second vector represents physical output divided by the slope bound. -/
def Samples {N : ℕ} (u v : Vec (N+1)) :=
  u 0 = 1 ∧ (∀ i, |u i| ≤ 1) ∧ K v (u-v)

def Window (h : Sig) (N : ℕ) := ∃ u v : Vec (N+1), Samples u v ∧
  ∀ i : Fin (N+1), |u i - part h (pad v) i.val (N+1-i.val)| ≤ mass h (N+1-i.val)

def takeV (s : Sig) (N : ℕ) : Vec (N+1) := fun i => s i.val
theorem takeBox {p : Pair} (hp : Box p) (N) : Samples (takeV p.1 N) (takeV p.2 N) := by
  obtain ⟨φ,hf,e⟩ := hp.2.1.realize hp.2.2
  refine ⟨hp.1, fun i => hp.2.2 _,?_⟩
  have g := graph hf (takeV p.1 N)
  have a : φ ∘ takeV p.1 N = takeV p.2 N := funext fun _ => e _
  change K (φ ∘ takeV p.1 N) (takeV p.1 N - (φ ∘ takeV p.1 N)) at g
  rw [a] at g
  exact g

theorem padBox {N : ℕ} {u v : Vec (N+1)} (b : Samples u v) : Box (pad u,pad v) := by
  have e (i) : pad (u-v) i = pad u i-pad v i := by unfold pad; split <;> simp
  have g (i j) := padOrd b.2.2 i j
  simp only [Compat,e] at g
  refine ⟨(padAt u 0).trans b.1,⟨fun i => ?_,g⟩,fun i => ?_⟩
  · simpa [padEnd u (N+1) le_rfl,padEnd v (N+1) le_rfl] using g i (N+1)
  change |pad u i| ≤ 1
  unfold pad; split
  · exact b.2.1 _
  simp

theorem takePart (h y : Sig) (N i m) (l : i+m ≤ N+1) :
    part h (pad (takeV y N)) i m = part h y i m := by
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  simp [pad,takeV,show i+j < N+1 by omega]

theorem shorten (hh : Summable fun j => ‖h j‖) (b : ∀ i, |y i| ≤ 1)
    {i m n : ℕ} (l : m ≤ n) (r : |s i-part h y i n| ≤ mass h n) :
    |s i-part h y i m| ≤ mass h m := by
  let f (j) := h j * y (i+j)
  have a : |∑ j ∈ Ico m n, f j| ≤ ∑ j ∈ Ico m n, |h j| := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun j _ => ?_
    unfold f; rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (b _)
  have e : s i-part h y i m = (s i-part h y i n) + ∑ j ∈ Ico m n, f j := by
    unfold part f; rw [← sum_range_add_sum_Ico _ l]; ring
  rw [e]
  apply (abs_add_le _ _).trans
  linarith only [r,a,mass_eq hh n,mass_eq hh m,sum_range_add_sum_Ico (fun j => |h j|) l]

theorem all_windows (hh : Summable fun j => ‖h j‖) : Past h ↔ ∀ N, Window h N := by
  constructor
  · rintro ⟨p,b,r⟩ N
    refine ⟨_,_,takeBox b N,fun i => ?_⟩
    rw [takePart _ _ _ _ _ (by omega)]
    exact r _ _
  intro w
  apply compactPast
  intro N
  obtain ⟨u,v,b,r⟩ := w N
  have c := padBox b
  have a := eps_pos N
  refine ⟨_,c.1,c.2.1,fun i => (c.2.2 i).trans (by linarith),fun i m l => ?_⟩
  let j : Fin (N+1) := ⟨i,by omega⟩
  have e := r j
  rw [← padAt u j] at e
  have yb (k) : |pad v k| ≤ 1 := (coord (c.2.1.1 k)).trans (c.2.2 k)
  exact (shorten hh yb (show m ≤ N+1-j.val by dsimp [j];omega) e).trans
    (by nlinarith [mass_nn h m])

theorem scaled {κ : ℝ} (hh : Summable fun k => ‖h k‖) :
    Summable fun k => ‖(κ • h) k‖ := by
  simpa only [Pi.smul_apply,norm_smul] using hh.mul_left ‖κ‖

/-- Finite peak exclusion for an absolutely summable convolution kernel.
N denotes the number of samples before the terminal coordinate. -/
theorem absolute_iff {κ : ℝ} (hk : 0 < κ) (hh : Summable fun k => ‖h k‖) :
    Physical h κ ↔ ∃ N, ¬ Window (κ • h) N := by
  rw [IO.normalize h hk,← gain_iff (scaled hh),gain_past (scaled hh),
      all_windows (scaled hh),not_forall]

theorem energy_iff {κ : ℝ} (hk : 0 < κ) (hz : h 0 = 0) (hh : Summable fun k => ‖h k‖) :
    (∀ φ : ℝ → ℝ, φ 0 = 0 →
      (∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ κ*(b-a)) →
      ∀ d, FiniteEnergy (energy ℝ) d →
      FiniteEnergy (energy ℝ) (φ ∘ solve h φ 1 d)) ↔ ∃ N, ¬ Window (κ • h) N := by
  rw [← absolute_iff hk hh,← not_iff_not]
  rw [← (equivalence hk hz hh).2.2.1,witness_iff hk hz hh]
  push Not
  constructor
  · rintro ⟨φ,a,b,d,c,e⟩
    exact ⟨φ,d,a,b,c,e⟩
  rintro ⟨φ,d,a,b,c,e⟩
  exact ⟨φ,a,b,d,c,e⟩
end Peak
