module
public import InputOutput.DiscreteTime.RecoveryBase
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology
variable {h : Sig}

theorem commute (h v : Sig) (m : ℕ) : conv h (shift ℝ m v) = shift ℝ m (conv h v) := by
  funext n
  rw [conv_eval,shift_apply]
  split
  next hm =>
    rw [conv_eval]
    symm
    trans ∑ i ∈ range (n-m+1), h i * shift ℝ m v (n-i)
    · apply sum_congr rfl
      intro i hi
      simp only [mem_range] at hi
      rw [shift_apply,ite_eq_left (by omega),Nat.sub_right_comm n i m]
    apply sum_subset (range_mono (by omega))
    intro i hi hj
    simp only [mem_range] at hi hj
    rw [shift_apply,ite_eq_right (by omega),mul_zero]
  next hm =>
    apply sum_eq_zero
    intro i _
    rw [shift_apply,ite_eq_right (by omega),mul_zero]

theorem monoE (v : Sig) {n m : ℕ} (hn : n ≤ m) : E v n ≤ E v m := by
  rw [esq,esq]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => sq_nonneg _)

theorem far {d r : Sig} {b e t : ℝ} (hb : Bound d b) (he : Bound r e)
    (ht : 0 < t) (k : ℕ) : ∃ m ≥ k, Bound (d + shift ℝ m r) (b+t+2*e) := by
  let S := Set.range (E d)
  have bd : BddAbove S := ⟨b,by rintro _ ⟨n,rfl⟩; exact hb n⟩
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (E d))
    (show sSup S-t < sSup S by linarith)
  let m := max k n
  refine ⟨m,le_max_left _ _,?_⟩
  intro T
  let v := shift ℝ m r
  have eq (i) (hi : i ≤ m) : E (d+v) i = E d i := by
    apply econgr
    intro j hj
    simp [v,shift_apply,show ¬ m ≤ j by omega]
  change E (d+v) T ≤ _
  rcases le_total T m with l|l
  · rw [eq T l]; linarith [hb T,he T,enn r T]
  have diff : E (d+v) T - E (d+v) m ≤
      2*(E d T-E d m)+2*(E v T-E v m) := by
    simp only [esq,← sum_Ico_eq_sub _ l,mul_sum,← sum_add_distrib,Pi.add_apply]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (d i-v i)]
  have hv : E v T ≤ e := by
    apply le_trans _ (he T)
    simpa using (shift_gain ℝ m).2 r T
  rw [eq m le_rfl] at diff
  have hs : E d T ≤ sSup S := le_csSup bd ⟨T,rfl⟩
  change sSup S-t < E d n at hn
  linarith [monoE d (show n ≤ m from le_max_right _ _),hb T,enn v m]

structure Pair where
  len : ℕ
  y : Sig
  x : Sig
  ey : Ends y len
  ex : Ends x len

def Pair.pt (a : Pair) (i : ℕ) := (a.y i,a.x i)
def Copies (a b c : Pair) := a.len ≤ c.len ∧
  (∀ i, i < a.len → c.pt i = a.pt i) ∧
  (∀ i, a.len ≤ i → ∃ j, c.pt i = b.pt j)


theorem copies (a b : Pair) {B e t : ℝ} (ha : Bound (res h a.y a.x) B)
    (hb : Bound (res h b.y b.x) e) (ht : 0 < t) (k : ℕ) :
    ∃ c : Pair, Copies a b c ∧ E c.y c.len = E a.y a.len + k*E b.y b.len ∧
      Bound (res h c.y c.x) (B+k*(t+2*e)) := by
  induction k with
  | zero =>
    refine ⟨a,⟨le_rfl,fun _ _ => rfl,fun i hi => ⟨b.len,?_⟩⟩,by simp,by simpa⟩
    simp [Pair.pt,a.ey i hi,a.ex i hi,b.ey _ le_rfl,b.ex _ le_rfl]
  | succ k ih =>
    obtain ⟨c,⟨hl,ho,hn⟩,eq,hc⟩ := ih
    obtain ⟨m,hm,hd⟩ := far hc hb ht c.len
    have ends {u v : Sig} (hu : Ends u c.len) (hv : Ends v b.len) :
        Ends (u+shift ℝ m v) (m+b.len) := by
      intro i hi
      simp [hu i (by omega),shift_apply,show m ≤ i by omega,hv (i-m) (by omega)]
    let d : Pair := ⟨m+b.len,c.y+shift ℝ m b.y,c.x+shift ℝ m b.x,
      ends c.ey b.ey,ends c.ex b.ex⟩
    have old (i) (hi : i < m) : d.pt i = c.pt i := by
      simp [Pair.pt,d,shift_apply,hi.not_ge]
    have new (i) (hi : m ≤ i) : d.pt i = b.pt (i-m) := by
      simp [Pair.pt,d,shift_apply,hi,c.ey i (hm.trans hi),c.ex i (hm.trans hi)]
    refine ⟨d,⟨hl.trans (hm.trans (Nat.le_add_right _ _)),
      fun i hi => (old i (by omega)).trans (ho i hi),?_⟩,?_,?_⟩
    · intro i hi
      rcases lt_or_ge i m with l|l
      · rw [old i l]; exact hn i hi
      exact ⟨_,new i l⟩
    · have em : E d.y m = E c.y c.len :=
        (econgr (u:=d.y) (v:=c.y) (n:=m) fun i hi => congrArg Prod.fst (old i hi)).trans
          (le_antisymm (eend c.ey m) (monoE c.y hm))
      have enew (i) : d.y (m+i) = b.y i := by
        have hh : d.y (m+i) = b.y (m+i-m) := congrArg Prod.fst (new _ (Nat.le_add_right m i))
        simpa using hh
      change E d.y (m+b.len) = _
      rw [esq,sum_range_add,← esq,em,eq,Nat.cast_succ]
      simp only [enew,← esq]
      ring
    · change Bound (res h (c.y+shift ℝ m b.y) (c.x+shift ℝ m b.x)) _
      rw [show res h (c.y+shift ℝ m b.y) (c.x+shift ℝ m b.x) =
        res h c.y c.x + shift ℝ m (res h b.y b.x) by
          unfold res; rw [map_add,commute,map_sub,map_add]; abel]
      rw [Nat.cast_succ,show B+((k:ℝ)+1)*(t+2*e) = B+k*(t+2*e)+t+2*e by ring]
      exact hd

end DiscreteIQC.IO.Recovery
