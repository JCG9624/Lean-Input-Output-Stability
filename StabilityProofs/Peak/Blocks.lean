import StabilityProofs.Peak.Compact
noncomputable section
namespace Peak
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset Filter
open scoped Topology
set_option maxHeartbeats 1500000
variable {h s y : Sig}
def lag (s : Sig) (t j : ℕ) := if j ≤ t then s (t-j) else 0
@[simp] theorem lag0 (s : Sig) (t) : lag s t 0 = s t := by simp [lag]
theorem lag_add (s : Sig) (t i j) :
    lag (fun u => lag s u j) t i = lag s t (i+j) := by
  simp only [lag]; split_ifs <;> first | rfl | omega | rw [Nat.sub_sub]
theorem lagE (s : Sig) (j n : ℕ) : E (fun t => lag s t j) n ≤ E s n := by
  simp only [esq]
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ',sum_range_succ]
      simpa [lag] using (ih n).trans (le_add_of_nonneg_right (sq_nonneg (s n)))

def peak (s : Sig) (L : ℕ) : Sig := fun t =>
  (range (L+1)).sup' (by simp) (fun j => |lag s t j|)
theorem pk (s : Sig) (t : ℕ) {i L : ℕ} (hi : i ≤ L) : |lag s t i| ≤ peak s L t :=
  le_sup' (fun j => |lag s t j|) (mem_range.mpr (Nat.lt_succ_of_le hi))
theorem pk0 (s : Sig) (L t) : |s t| ≤ peak s L t := by simpa using pk s t (Nat.zero_le L)
theorem pn (s : Sig) (L t) : 0 ≤ peak s L t := (abs_nonneg _).trans (pk0 s L t)
theorem hits (s : Sig) (L t) : ∃ i ≤ L, peak s L t = |lag s t i| := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup' (show (range (L+1)).Nonempty by simp) (fun j => |lag s t j|)
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),e⟩

theorem energy_peak (s : Sig) (L n) : E (peak s L) n ≤ ((L:ℝ)+1)*E s n := by
  rw [esq]
  have b (t) : peak s L t ^ 2 ≤ ∑ j ∈ range (L+1), lag s t j ^ 2 := by
    obtain ⟨i,hi,e⟩ := hits s L t
    rw [e,sq_abs]
    exact single_le_sum (f:=fun j => lag s t j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hi))
  apply (sum_le_sum (s:=range n) fun t _ => b t).trans
  rw [sum_comm]
  have l := sum_le_sum (s:=range (L+1)) fun j _ => lagE s j n
  simpa [esq] using l

theorem double (s : Sig) (L t) :
    peak s (2*L) t ≤ max (peak s L t) (lag (peak s L) t L) := by
  obtain ⟨i,hi,e⟩ := hits s (2*L) t
  rw [e]
  by_cases h : i ≤ L
  · exact (pk s t h).trans (le_max_left _ _)
  by_cases g : L ≤ t
  · apply le_trans _ (le_max_right _ _)
    rw [lag,lag,ite_eq_left g]
    have a := pk s (t-L) (show i-L ≤ L by omega)
    simpa [lag,show (i-L ≤ t-L) ↔ i ≤ t by omega,show t-L-(i-L) = t-i by omega] using a
  rw [lag,ite_eq_right (by omega),abs_zero]
  exact (pn s L t).trans (le_max_left _ _)

theorem doubleE (s : Sig) (L n) : E (peak s (2*L)) n ≤ 2*E (peak s L) n := by
  have l := lagE (peak s L) L n
  have b : E (peak s (2*L)) n ≤ E (peak s L) n + E (fun t => lag (peak s L) t L) n := by
    simp only [esq,← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    rcases le_max_iff.mp (double s L t) with c|c
    · nlinarith [pn s (2*L) t,sq_nonneg (lag (peak s L) t L)]
    nlinarith [pn s (2*L) t,sq_nonneg (peak s L t)]
  linarith

def ker (h : Sig) : Sig := fun j => |h j|
def far (h s : Sig) (M L : ℕ) := conv (tail (ker h) M) (peak s (2*L))
theorem farE (hh : Summable fun k => ‖h k‖) (s : Sig) (M L n) :
    E (far h s M L) n ≤ (mass h M)^2 * (2*E (peak s L) n) := by
  have hk : Summable fun k => ‖ker h k‖ := by simpa [ker,Real.norm_eq_abs] using hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (doubleE s L n) (sq_nonneg _))
  simpa [ker,Real.norm_eq_abs,mass,far] using (tailGain hk M).2 (peak s (2*L)) n

theorem lagConv (h y : Sig) (t i M : ℕ) (hm : t < M) :
    lag (conv h y) t i = ∑ j ∈ range M, h j * lag y t (i+j) := by
  by_cases g : i ≤ t
  · rw [lag,ite_eq_left g,conv_eval,← sum_range_add_sum_Ico (fun j => h j * lag y t (i+j))
      (show t-i+1 ≤ M by omega)]
    rw [sum_eq_zero (s:=Ico (t-i+1) M) (fun j hj => by
      have := (mem_Ico.mp hj).1
      simp [lag,show ¬i+j ≤ t by omega]),add_zero]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [lag,ite_eq_left (by omega),Nat.sub_sub]
  simp [lag,g,show ∀ j, ¬i+j ≤ t by intros; omega]
end Peak
