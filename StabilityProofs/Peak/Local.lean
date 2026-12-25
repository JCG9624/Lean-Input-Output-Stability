import StabilityProofs.Peak.Blocks
noncomputable section
namespace Peak
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset Filter
open scoped Topology
set_option maxHeartbeats 1500000
variable {h s y : Sig}

theorem remainder (hh : Summable fun k => ‖h k‖)
    (hy : ∀ i, |y i| ≤ |s i|) (t k m M L : ℕ) (hm : m ≤ M) (hk : k+M ≤ 2*L) :
    |lag s t k - ∑ j ∈ range m, h j * lag y t (k+j)| ≤
      peak (s-conv h y) (2*L) t + mass h m * peak s (2*L) t + far h s M L t := by
  let R := t+M+1
  let f (j : ℕ) := h j * lag y t (k+j)
  have ly (j) : |lag y t (k+j)| ≤ |lag s t (k+j)| := by
    simp only [lag]; split; exact hy _; exact le_rfl
  have lo : |∑ j ∈ Ico m M, f j| ≤ mass h m * peak s (2*L) t := by
    have w : (∑ j ∈ Ico m M, |h j|) ≤ mass h m := by
      linarith [mass_eq hh m,mass_eq hh M,mass_nn h M,sum_range_add_sum_Ico (fun j => |h j|) hm]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right w (pn _ _ _)))
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have := (mem_Ico.mp hj).2
    unfold f; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((ly j).trans (pk s t (by omega))) (abs_nonneg _)
  have hi : |∑ j ∈ Ico M R, f j| ≤ far h s M L t := by
    unfold far
    rw [← lag0 (conv _ _) t,lagConv _ _ _ 0 R (by unfold R; omega),
      ← sum_range_add_sum_Ico _ (show M ≤ R by unfold R;omega)]
    rw [sum_eq_zero (s:=range M) (fun j hj => by simp [tail,mem_range.mp hj]),zero_add]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun j hj => ?_
    simp only [f,abs_mul,tail,not_lt.mpr (mem_Ico.mp hj).1,ite_false,ker,zero_add]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (ly j).trans
    rw [add_comm k j,← lag_add,lag]
    conv_rhs => rw [lag]
    split
    · exact pk s _ (by omega)
    simp
  have e : lag s t k - ∑ j ∈ range m, f j =
      (lag (s-conv h y) t k + ∑ j ∈ Ico m M, f j) + ∑ j ∈ Ico M R, f j := by
    have v : lag (s-conv h y) t k = lag s t k - lag (conv h y) t k := by
      simp only [lag,Pi.sub_apply]; split <;> simp
    rw [v,lagConv _ _ t k R (by unfold R;omega)]
    change _ = lag s t k - (∑ j ∈ range R, f j) + _ + _
    rw [← sum_range_add_sum_Ico f (show M ≤ R by unfold R;omega),
       ← sum_range_add_sum_Ico f hm]
    ring
  change |lag s t k - ∑ j ∈ range m, f j| ≤ _
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (pk _ _ (by omega)) lo)) hi)

theorem makeApprox (hh : Summable fun k => ‖h k‖) {φ : ℝ → ℝ} (hf : Slope φ)
    (s : Sig) (t N M L : ℕ) (hn : N ≤ M) (hl : N+M ≤ L)
    (a : ℝ) (hp : 0 < peak s L t)
    (hp' : peak s (2*L) t ≤ (1+a)*peak s L t)
    (hd : peak (s-conv h (φ ∘ s)) (2*L) t + far h s M L t ≤ a*peak s L t) :
    ∃ p, Approx h N a p := by
  obtain ⟨k,hk,e⟩ := hits s L t
  let c := lag s t k
  have hc : |c| = peak s L t := e.symm
  have hc0 : 0 < |c| := hc.symm ▸ hp
  let u : Sig := fun i => if i ≤ N then lag s t (k+i) else 0
  let v := φ ∘ u
  have ve (i) (hi : i ≤ N) : v i = lag (φ ∘ s) t (k+i) := by
    simp only [v,Function.comp_apply,u,ite_eq_left hi,lag]; split <;> simp [hf.1]
  refine ⟨⟨fun i => u i/c,fun i => v i/c⟩,?_,?_,?_,?_⟩
  · change u 0/c = 1
    simpa [u,c] using div_self (abs_pos.mp hc0)
  · have g : Graph u v := gr hf u
    constructor
    · intro i
      change 0 ≤ v i/c * (u i/c-v i/c)
      rw [← sub_div,div_mul_div_comm]
      exact div_nonneg (g.1 _) (mul_self_nonneg _)
    intro i j
    change 0 ≤ (v i/c-v j/c)*((u i/c-v i/c)-(u j/c-v j/c))
    simp only [← sub_div,div_mul_div_comm]
    exact div_nonneg (g.2 _ _) (mul_self_nonneg _)
  · intro i
    change |u i/c| ≤ _
    rw [abs_div,div_le_iff₀ hc0,hc]
    apply le_trans _ hp'
    unfold u; split
    · exact pk _ _ (by omega)
    simpa using pn s (2*L) t
  intro i m him
  have w : part h (fun j => v j/c) i m =
      (∑ j ∈ range m, h j * lag (φ ∘ s) t (k+i+j))/c := by
    unfold part
    rw [Finset.sum_div]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    dsimp only
    rw [ve _ (by omega),Nat.add_assoc,mul_div_assoc]
  change |u i/c - part h (fun j => v j/c) i m| ≤ _
  rw [w,← sub_div,abs_div,div_le_iff₀ hc0,hc,show u i = lag s t (k+i) by simp [u,show i ≤ N by omega]]
  have q := remainder hh (s:=s) (y:=φ ∘ s) (fun j => coord ((gr hf s).1 j)) t (k+i) m M L
    (by omega) (by omega)
  linarith only [q,hd,mul_le_mul_of_nonneg_left hp' (mass_nn h m)]
end Peak
