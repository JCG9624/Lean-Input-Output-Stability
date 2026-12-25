module
public import InputOutput.DiscreteTime.RecoveryAppend
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology
variable {h : Sig}

theorem room (a : Pair) (ha : Strict a.y a.x) (n : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, i < n → ∀ u v : ℝ, |u| < t → |v| < t → 0 ≤ u*v →
      Compat (a.y i) (a.x i) u v := by
  induction n with
  | zero => exact ⟨1,one_pos,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,H⟩ := ih
    have aux : ∃ r : ℝ, 0 < r ∧ ∀ u v : ℝ, |u| < r → |v| < r → 0 ≤ u*v →
        Compat (a.y n) (a.x n) u v := by
      rcases ha n with ⟨hy,hx⟩|hpos
      · exact ⟨1,one_pos,fun u v _ _ h => by simpa [Compat,hy,hx]⟩
      rcases mul_pos_iff.mp hpos with ⟨p,q⟩|⟨p,q⟩
      · refine ⟨_,lt_min p q,fun u v hu hv _ => mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr ?_)⟩
        · exact (le_abs_self u).trans (lt_min_iff.mp hu).1.le
        · exact (le_abs_self v).trans (lt_min_iff.mp hv).2.le
      · refine ⟨_,lt_min (neg_pos.mpr p) (neg_pos.mpr q),fun u v hu hv _ =>
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ?_) (sub_nonpos.mpr ?_)⟩
        · linarith [(lt_min_iff.mp hu).1,neg_le_abs u]
        · linarith [(lt_min_iff.mp hv).2,neg_le_abs v]
    obtain ⟨r,hr,J⟩ := aux
    refine ⟨_,lt_min ht hr,?_⟩
    intro i hi u v hu hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
    · exact H i l u v (lt_min_iff.mp hu).1 (lt_min_iff.mp hv).1
    exact J u v (lt_min_iff.mp hu).2 (lt_min_iff.mp hv).2

theorem tiny (hh : Summable fun i => ‖h i‖) (hp : Packets h) {ε t : ℝ}
    (he : 0 < ε) (ht : 0 < t) :
    ∃ b : Pair, Ordered b.y b.x ∧ Strict b.y b.x ∧
      (∀ i, |b.y i| < t ∧ |b.x i| < t) ∧ 0 < E b.y b.len ∧ E b.y b.len ≤ 1 ∧
      Bound (res h b.y b.x) (ε*E b.y b.len) := by
  obtain ⟨n,y,x,hy,hx,ho,hs,hp',hb⟩ := tight hh hp he
  let A := 2+E y n+E x n
  have hA : 1 < A := by unfold A; linarith [enn x n]
  let c := min t 1 / A
  have hc : 0 < c := div_pos (lt_min ht one_pos) (by linarith)
  have eq : c*A = min t 1 := div_mul_cancel₀ _ (by linarith)
  have h1 : c*A ≤ 1 := eq.le.trans (min_le_right _ _)
  have hc1 : c ≤ 1 := by nlinarith
  have size {v : Sig} (hv : Ends v n) (hl : 1+E v n < A) (i : ℕ) : |(c • v) i| < t := by
    have hi : v i ^ 2 ≤ E v n := by
      apply le_trans _ (eend hv (i+1))
      change v i ^ 2 ≤ E v (i+1)
      rw [esq,sum_range_succ,← esq]
      exact le_add_of_nonneg_left (enn _ _)
    have hi' : |v i| < A := by
      rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (v i-1),sq_nonneg (v i+1)]
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hc]
    exact (mul_lt_mul_of_pos_left hi' hc).trans_le (eq.le.trans (min_le_left _ _))
  refine ⟨⟨n,c • y,c • x,fun i hi => by simp [hy i hi],fun i hi => by simp [hx i hi]⟩,
    ?_,?_,fun i => ⟨size hy (by unfold A; linarith [enn x n]) i,
      size hx (by unfold A; linarith) i⟩,?_,?_,?_⟩
  · intro i j
    change 0 ≤ (c*y i-c*y j)*(c*x i-c*x j)
    rw [← mul_sub,← mul_sub,mul_mul_mul_comm]
    exact mul_nonneg (by positivity) (ho i j)
  · intro i
    rcases hs i with ⟨p,q⟩|p
    · left; simp [p,q]
    right
    change 0 < c*y i*(c*x i)
    rw [mul_mul_mul_comm]
    exact mul_pos (by positivity) p
  · change 0 < E (c • y) n
    rw [esmul]; positivity
  · change E (c • y) n ≤ 1
    rw [esmul,pow_two,mul_assoc]
    have l : c * E y n ≤ 1 := (mul_le_mul_of_nonneg_left
      (show E y n ≤ A by unfold A; linarith [enn x n]) hc.le).trans h1
    exact (mul_le_of_le_one_right hc.le l).trans hc1
  intro T
  change E (res h (c • y) (c • x)) T ≤ ε*E (c • y) n
  rw [show res h (c • y) (c • x) = c • res h y x by
    unfold res; rw [map_smul,smul_sub,smul_add],esmul,esmul,mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (hb T) (sq_nonneg _)


def rate (n : ℕ) : ℝ := (1/2:ℝ)^n
theorem rp (n : ℕ) : 0 < rate n := by unfold rate; positivity
structure Good (h : Sig) (n : ℕ) extends Pair where
  ord : Ordered y x
  strict : Strict y x
  long : n < len
  big : (n:ℝ) ≤ E y len
  budget : Bound (res h y x) (2-2*rate n)

def Next (n : ℕ) (a c : Pair) := a.len < c.len ∧
  (∀ i, i < a.len → c.pt i = a.pt i) ∧ (∀ i, a.len ≤ i → |c.y i| ≤ rate n)

theorem grow (hh : Summable fun i => ‖h i‖) (hp : Packets h) {n : ℕ} (a : Good h n) :
    ∃ c : Good h (n+1), Next n a.toPair c.toPair := by
  obtain ⟨r,hr,H⟩ := room a.toPair a.strict a.len
  let ε := rate n/8
  have he : 0 < ε := div_pos (rp n) (by norm_num)
  obtain ⟨b,bo,bs,bt,bp,bl,bb⟩ := tiny hh hp he (lt_min hr (rp n))
  let z := E b.y b.len
  let k := ⌊1/z⌋₊ + 1
  have hk : 1 < k*z := (div_lt_iff₀ bp).mp (by
    change 1/z < (k:ℝ)
    simp only [k,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _)
  have hk' : (k:ℝ)*z ≤ 2 := by
    have l := (le_div_iff₀ (show 0 < z from bp)).mp (Nat.floor_le (show 0 ≤ 1/z from
      div_nonneg zero_le_one bp.le))
    simp only [k,Nat.cast_add,Nat.cast_one]
    change z ≤ 1 at bl
    linarith
  obtain ⟨c,⟨hl,ho,hn⟩,eq,hb⟩ := copies a.toPair b a.budget bb (mul_pos he bp) k
  have old (i) (hi : i < a.len) : c.y i = a.y i ∧ c.x i = a.x i :=
    Prod.mk.inj (ho i hi)
  have new (i) (hi : a.len ≤ i) : ∃ j, c.y i = b.y j ∧ c.x i = b.x j := by
    obtain ⟨j,hj⟩ := hn i hi
    exact ⟨j,Prod.mk.inj hj⟩
  have mix (i j) (hi : i < a.len) (hj : a.len ≤ j) : Compat (c.y i) (c.x i) (c.y j) (c.x j) := by
    obtain ⟨l,p,q⟩ := new j hj
    rw [(old i hi).1,(old i hi).2,p,q]
    apply H i hi _ _ (lt_min_iff.mp (bt l).1).1 (lt_min_iff.mp (bt l).2).1
    rcases bs l with ⟨u,_⟩|u
    · simp [u]
    exact u.le
  have ord : Ordered c.y c.x := by
    intro i j
    rcases lt_or_ge i a.len with hi|hi <;> rcases lt_or_ge j a.len with hj|hj
    · rw [(old i hi).1,(old i hi).2,(old j hj).1,(old j hj).2]; exact a.ord i j
    · exact mix i j hi hj
    · unfold Compat; rw [← neg_sub (c.y j),← neg_sub (c.x j),neg_mul_neg]; exact mix j i hj hi
    obtain ⟨l,p,q⟩ := new i hi
    obtain ⟨m,u,v⟩ := new j hj
    rw [p,q,u,v]; exact bo l m
  have st : Strict c.y c.x := by
    intro i
    rcases lt_or_ge i a.len with hi|hi
    · rw [(old i hi).1,(old i hi).2]; exact a.strict i
    obtain ⟨j,p,q⟩ := new i hi
    rw [p,q]; exact bs j
  change E c.y c.len = E a.y a.len + k*z at eq
  have longer : a.len < c.len := by
    apply lt_of_le_of_ne hl
    intro l
    have ef : E c.y a.len = E a.y a.len := econgr fun i hi => (old i hi).1
    rw [← l] at eq
    linarith
  refine ⟨⟨c,ord,st,lt_of_le_of_lt a.long longer,?_,?_⟩,
    longer,ho,?_⟩
  · rw [Nat.cast_succ]; linarith [a.big]
  · intro T
    apply (hb T).trans
    change 2-2*rate n+k*(ε*z+2*(ε*z)) ≤ 2-2*rate (n+1)
    rw [show rate (n+1) = rate n*(1/2) by simp [rate,pow_succ]]
    have l := mul_le_mul_of_nonneg_left hk' he.le
    unfold ε at *
    linarith
  intro i hi
  obtain ⟨j,p,_⟩ := new i hi
  rw [p]; exact (lt_min_iff.mp (bt j).1).2.le

end DiscreteIQC.IO.Recovery
