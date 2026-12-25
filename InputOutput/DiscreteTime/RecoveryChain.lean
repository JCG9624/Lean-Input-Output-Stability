module
public import InputOutput.DiscreteTime.RecoveryGrow
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DiscreteIQC.IO.Recovery
open OZF Finset Filter
open scoped Topology
variable {h : Sig}

def start (h : Sig) : Good h 0 where
  len := 1
  y := 0
  x := 0
  ey := by simp [Ends]
  ex := by simp [Ends]
  ord := by simp [Ordered,Compat]
  strict := by simp [Strict]
  long := by decide
  big := by simp [esq]
  budget := by intro T; change E (res h 0 0) T ≤ _; simp [res,esq,rate]

theorem chain (hh : Summable fun i => ‖h i‖) (hp : Packets h) :
    ∃ y x : Sig, Ordered y x ∧ y 0 = 0 ∧ x 0 = 0 ∧ (∀ i, |y i| ≤ 1) ∧
      Tendsto y atTop (𝓝 0) ∧ (∀ n : ℕ, ∃ m, (n:ℝ) ≤ E y m) ∧ Bound (res h y x) 2 := by
  let A : ∀ n, Good h n := Nat.rec (motive:=fun n => Good h n) (start h)
    (fun _ a => (grow hh hp a).choose)
  have step (n) : Next n (A n).toPair (A (n+1)).toPair := (grow hh hp (A n)).choose_spec
  let y : Sig := fun i => (A i).y i
  let x : Sig := fun i => (A i).x i
  have keep {n i : ℕ} (hi : i < (A n).len) {k : ℕ} (hk : n ≤ k) :
      i < (A k).len ∧ (A k).pt i = (A n).pt i := by
    induction hk with
    | refl => exact ⟨hi,rfl⟩
    | @step k _ ih => exact ⟨ih.1.trans (step k).1,((step k).2.1 i ih.1).trans ih.2⟩
  have fix (n i) (hi : i < (A n).len) : y i = (A n).y i ∧ x i = (A n).x i := by
    have e : (A i).pt i = (A n).pt i :=
      (keep (A i).long (le_max_left i n)).2.symm.trans (keep hi (le_max_right i n)).2
    exact Prod.mk.inj e
  have small (n i) (hi : (A n).len ≤ i) : |y i| ≤ rate n := by
    have aux (k) (hk : n ≤ k) : |(A k).y i| ≤ rate n := by
      induction hk with
      | refl => simp [(A n).ey i hi,(rp n).le]
      | @step k l ih =>
        rcases lt_or_ge i (A k).len with p|p
        · rw [show (A (k+1)).y i = (A k).y i from congrArg Prod.fst ((step k).2.1 i p)]
          exact ih
        exact ((step k).2.2 i p).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) l)
    exact aux i (le_trans (A n).long.le hi)
  have z : y 0 = 0 := rfl
  refine ⟨y,x,?_,z,rfl,?_,?_,?_,?_⟩
  · intro i j
    let n := max i j
    obtain ⟨p,q⟩ := fix n i (lt_of_le_of_lt (le_max_left _ _) (A n).long)
    obtain ⟨r,s⟩ := fix n j (lt_of_le_of_lt (le_max_right _ _) (A n).long)
    rw [p,q,r,s]; exact (A n).ord i j
  · intro i
    cases i with
    | zero => simp [z]
    | succ i => simpa [rate] using small 0 (i+1) (show 1 ≤ i+1 by omega)
  · rw [Metric.tendsto_nhds]
    intro ε he
    have ht : Tendsto rate atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
    filter_upwards [eventually_ge_atTop (A n).len] with i hi
    rw [Real.dist_eq,sub_zero]
    exact (small n i hi).trans_lt hn
  · intro n
    refine ⟨(A n).len,?_⟩
    rw [econgr (u:=y) (v:=(A n).y) (n:=(A n).len) fun i hi => (fix n i hi).1]
    exact (A n).big
  intro T
  have eq : E (res h y x) T = E (res h (A T).y (A T).x) T := by
    apply econgr
    intro i hi
    obtain ⟨p,q⟩ := fix T i (hi.trans (A T).long)
    simp only [res,Pi.sub_apply,Pi.add_apply,p,q,conv_eval]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [(fix T (i-j) (lt_of_le_of_lt (Nat.sub_le _ _) (hi.trans (A T).long))).1]
  change E (res h y x) T ≤ _
  rw [eq]
  exact ((A T).budget T).trans (by linarith [rp T])

end DiscreteIQC.IO.Recovery
