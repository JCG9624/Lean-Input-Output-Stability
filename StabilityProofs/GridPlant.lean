import StabilityProofs.GridFourier
noncomputable section
namespace DiscreteIQC.IO.Grid
open OZF Finset Periodic Recovery
open scoped Fin.NatCast ComplexConjugate Real InnerProductSpace
set_option maxHeartbeats 1200000
variable {p N : ℕ} [NeZero p] {h : Sig}

def lag (y : Vec p) (k : ℕ) : Vec p := fun t => y (t - (k:Fin p))

theorem ft_lag (y : Vec p) (k : ℕ) (m : Fin p) :
    ft (lag y k) m = phase (grid m)^k * ft y m := by
  unfold ft
  rw [← Equiv.sum_comp (Equiv.addRight (k:Fin p)),mul_sum]
  apply sum_congr rfl
  intro i _
  simp [lag,addχ,castχ,mul_left_comm,mul_comm]

variable (hh : Summable fun k => ‖h k‖)
include hh in
theorem ft_circ (y : Vec p) (m : Fin p) :
    ft (circ h hh p y) m = response h (grid m) * ft y m := by
  let f := fun i : Fin p => fun k : ℕ => χ m i * ((h k:ℂ) * (lag y k i:ℂ))
  have hs : ∀ i ∈ univ, Summable (f i) := by
    intro i _
    apply Summable.of_norm_bounded (hh.mul_right (bound y))
    intro k
    simp only [f,norm_mul,Complex.norm_real,χ,norm_pow,phase_norm,one_pow,one_mul]
    exact mul_le_mul_of_nonneg_left (bd y _) (norm_nonneg _)
  calc
    _ = ∑ i, ∑' k, f i k := by
      unfold ft
      apply sum_congr rfl
      intro i _
      simp [f,circ,lag,Complex.ofReal_tsum,tsum_mul_left]
    _ = _ := by
      rw [← Summable.tsum_finsetSum hs,response,← tsum_mul_right]
      apply tsum_congr
      intro k
      rw [mul_assoc,← ft_lag]
      simp only [ft,mul_sum,f]
      apply sum_congr rfl
      intros;ring

omit [NeZero p] in
theorem ft_sub (s y : Vec p) (m : Fin p) :
    ft (s-y) m = ft s m - ft y m := by
  simp [ft,mul_sub,sum_sub_distrib]

theorem delay_cast (i : Fin p) : (delays p i : Fin p) = ((p-1:ℕ):Fin p) - i := by
  rw [eq_sub_iff_add_eq]
  conv_lhs => rhs; rw [← i.cast_val_eq_self]
  rw [← Nat.cast_add,delays,Nat.sub_add_cancel (by omega)]

def tone (m i : Fin p) := phase (grid m)^delays p i

theorem tone_shift (m i : Fin p) (k : ℕ) :
    tone m (i-(k:Fin p)) = tone m i * phase (grid m)^k := by
  unfold tone
  rw [← castχ,← castχ m (delays p i),← castχ m k,delay_cast,delay_cast,
      sub_sub_eq_add_sub,add_sub_right_comm,addχ]

theorem eig (m i : Fin p) :
    liftC (circ h hh p) (tone m) i = response h (grid m) * tone m i := by
  let f := fun k : ℕ => (h k:ℂ) * tone m (i-(k:Fin p))
  have hs : Summable (fun k => ‖f k‖) := by
    simpa [f,tone,norm_pow,phase_norm] using hh
  have e : liftC (circ h hh p) (tone m) i = ∑' k, f k := by
    apply Complex.ext
    · rw [Complex.re_tsum hs.of_norm]
      simp [f,liftC,circ]
    · rw [Complex.im_tsum hs.of_norm]
      simp [f,liftC,circ]
  rw [e,response,← tsum_mul_right]
  apply tsum_congr
  intro k
  unfold f
  rw [tone_shift]
  ring

theorem zero_error (m : Fin p) (g : ℝ) :
    density (Periodic.P (circ h hh p) g)
      (freqWindow (delays p) (grid m) (H h (grid m) 1) 1) = -(p:ℝ) := by
  let x := fun i : Fin p => tone m i * (response h (grid m)-1)
  have w : freqWindow (delays p) (grid m) (H h (grid m) 1) 1 = Sum.elim (tone m) x := by
    funext i
    cases i <;> simp [freqWindow,tone,x,H]
  have e (i : Fin p) : Periodic.error (circ h hh p) (tone m) x i = 0 := by
    rw [Periodic.error,eig]
    unfold x
    ring
  rw [w,Periodic.complex_value]
  simp [e,tone,norm_pow,phase_norm]
end DiscreteIQC.IO.Grid
