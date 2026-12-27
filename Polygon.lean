import StabilityProofs.Theorem

/-! Explicit interpolation on the sorted set of distinct knot abscissae. -/
noncomputable section
namespace Multi.Explicit
open Finset
def Bounds (k : ℝ) (F : ℝ → ℝ) :=
  ∀ a b : ℝ, a ≤ b → F a ≤ F b ∧ F b - F a ≤ k * (b-a)

def ramp (F : ℝ → ℝ) (a b t : ℝ) :=
  F a + (F b - F a)/(b-a) * (max a t - a)

/-- Constant on each exterior ray and affine on successive intervals. -/
def chain (F : ℝ → ℝ) (a : ℝ) : List ℝ → ℝ → ℝ
  | [], _ => F a
  | b :: bs, t => if t ≤ b then ramp F a b t else chain F b bs t

variable {F : ℝ → ℝ} {a b t k : ℝ} {bs : List ℝ}

theorem ramp_right (F : ℝ → ℝ) (h : a < b) : ramp F a b b = F b := by
  unfold ramp
  rw [max_eq_right h.le, div_mul_cancel₀ _ (sub_pos.mpr h).ne', add_sub_cancel]

theorem ramp_bounds (H : Bounds k F) (hab : a < b) : Bounds k (ramp F a b) := by
  have hm := H a b hab.le
  have lo := div_nonneg (sub_nonneg.mpr hm.1) (sub_nonneg.mpr hab.le)
  have hi := (div_le_iff₀ (sub_pos.mpr hab)).mpr hm.2
  intro x y h
  have v := max_le_max (le_refl a) h
  have u : max a y - max a x ≤ y - x := by
    rcases le_total a y with l|l
    · rw [max_eq_right l]; linarith [le_max_right a x]
    rw [max_eq_left l]; linarith [le_max_left a x]
  unfold ramp
  constructor
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right v a) lo)
  rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right]
  exact (mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr v)).trans
    (mul_le_mul_of_nonneg_left u (lo.trans hi))

theorem splice {L R : ℝ → ℝ} (hl : Bounds k L) (hr : Bounds k R)
    (e : L b = R b) : Bounds k (fun t => if t ≤ b then L t else R t) := by
  intro x y h
  by_cases hy : y ≤ b
  · simp only [ite_eq_left hy, ite_eq_left (h.trans hy)]; exact hl x y h
  by_cases hx : x ≤ b
  · simp only [ite_eq_left hx, ite_eq_right hy]
    obtain ⟨m,n⟩ := hl x b hx
    obtain ⟨p,q⟩ := hr b y (le_of_not_ge hy)
    constructor <;> linarith
  simp only [ite_eq_right hx, ite_eq_right hy]
  exact hr x y h

theorem chain_left (F : ℝ → ℝ) (h : (a :: bs).Pairwise (· < ·)) (ht : t ≤ a) :
    chain F a bs t = F a := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    have hab := (List.pairwise_cons.mp h).1 b (by simp)
    simp [chain,ite_eq_left (ht.trans hab.le),ramp,max_eq_left ht]

theorem chain_bounds (hk : 0 ≤ k) (H : Bounds k F)
    (h : (a :: bs).Pairwise (· < ·)) : Bounds k (chain F a bs) := by
  induction bs generalizing a with
  | nil =>
    intro x y hxy
    exact ⟨le_rfl,by simp [chain,mul_nonneg hk (sub_nonneg.mpr hxy)]⟩
  | cons b bs ih =>
    obtain ⟨o,p⟩ := List.pairwise_cons.mp h
    have m := o b (by simp)
    exact splice (ramp_bounds H m) (ih p)
      ((ramp_right F m).trans (chain_left F p le_rfl).symm)

theorem chain_at (F : ℝ → ℝ) (h : (a :: bs).Pairwise (· < ·)) (ht : t ∈ a :: bs) :
    chain F a bs t = F t := by
  induction bs generalizing a with
  | nil => simp only [List.mem_singleton] at ht; subst t; rfl
  | cons b bs ih =>
    rcases List.mem_cons.mp ht with rfl|hm
    · exact chain_left _ h le_rfl
    obtain ⟨o,p⟩ := List.pairwise_cons.mp h
    rw [chain]
    rcases List.mem_cons.mp hm with rfl|m
    · rw [ite_eq_left le_rfl]; exact ramp_right _ (o _ (by simp))
    rw [ite_eq_right (not_le.mpr ((List.pairwise_cons.mp p).1 t m))]
    exact ih p hm

theorem chain_segment (F : ℝ → ℝ) {u v : ℝ} (h : (a :: bs).Pairwise (· < ·))
    (hu : u ∈ a :: bs) (hv : v ∈ a :: bs) (uv : u < v)
    (gap : ∀ z ∈ a :: bs, u < z → v ≤ z) (ut : u ≤ t) (tv : t ≤ v) :
    chain F a bs t = F u + (F v - F u)/(v-u) * (t-u) := by
  induction bs generalizing a with
  | nil => simp at hu hv; exact (uv.ne (hu.trans hv.symm)).elim
  | cons b bs ih =>
    obtain ⟨o,p⟩ := List.pairwise_cons.mp h
    have minA (x : ℝ) (hx : x ∈ a :: b :: bs) : a ≤ x := by
      rcases List.mem_cons.mp hx with rfl|m
      · exact le_rfl
      exact (o _ m).le
    have minB (x : ℝ) (hx : x ∈ b :: bs) : b ≤ x := by
      rcases List.mem_cons.mp hx with rfl|m
      · exact le_rfl
      exact ((List.pairwise_cons.mp p).1 _ m).le
    have mv := (List.mem_cons.mp hv).resolve_left (ne_of_gt ((minA u hu).trans_lt uv))
    rcases List.mem_cons.mp hu with rfl|mu
    · have eq := le_antisymm (gap b (by simp) (o b (by simp))) (minB v mv)
      subst v
      rw [chain,ite_eq_left tv,ramp,max_eq_right ut]
    have bt := (minB u mu).trans ut
    rcases bt.eq_or_lt with e|e
    · have eq := le_antisymm (minB u mu) (e ▸ ut : u ≤ b)
      subst u; subst t
      rw [chain,ite_eq_left le_rfl,ramp_right F (o b (by simp))]
      simp
    rw [chain,ite_eq_right (not_le.mpr e)]
    exact ih p mu mv (fun z hz => gap z (List.mem_cons_of_mem _ hz))

theorem chain_last (F : ℝ → ℝ) {z : ℝ} (h : (a :: bs).Pairwise (· < ·))
    (hz : z ∈ a :: bs) (last : ∀ x ∈ a :: bs, x ≤ z) (ht : z ≤ t) :
    chain F a bs t = F z := by
  induction bs generalizing a with
  | nil => simp at hz; subst z; rfl
  | cons b bs ih =>
    obtain ⟨o,p⟩ := List.pairwise_cons.mp h
    have bz := last b (by simp)
    have az := (o b (by simp)).trans_le bz
    rcases (bz.trans ht).eq_or_lt with e|e
    · have eq := le_antisymm bz (ht.trans e.ge)
      subst t; subst z
      rw [chain,ite_eq_left le_rfl,ramp_right F (o b (by simp))]
    rw [chain,ite_eq_right (not_le.mpr e)]
    exact ih p ((List.mem_cons.mp hz).resolve_left az.ne') (fun x hx => last x (List.mem_cons_of_mem _ hx))

def polygon (S : Finset ℝ) (F : ℝ → ℝ) : ℝ → ℝ :=
  match S.sort (· ≤ ·) with
  | [] => fun _ => 0
  | a :: bs => chain F a bs

/-- Includes both endpoints of every segment and both constant tails. -/
structure Fits (S : Finset ℝ) (F P : ℝ → ℝ) : Prop where
  atKnot : ∀ x ∈ S, P x = F x
  segment : ∀ u ∈ S, ∀ v ∈ S, u < v → (∀ z ∈ S, u < z → v ≤ z) →
    ∀ t, u ≤ t → t ≤ v → P t = F u + (F v - F u)/(v-u) * (t-u)
  left : ∀ u ∈ S, (∀ z ∈ S, u ≤ z) → ∀ t, t ≤ u → P t = F u
  right : ∀ u ∈ S, (∀ z ∈ S, z ≤ u) → ∀ t, u ≤ t → P t = F u

theorem polygon_spec (S : Finset ℝ) (hS : S.Nonempty) (hk : 0 ≤ k) (H : Bounds k F) :
    Bounds k (polygon S F) ∧ Fits S F (polygon S F) := by
  have h := S.sortedLT_sort.pairwise
  have m (x : ℝ) := (show x ∈ S.sort (· ≤ ·) ↔ x ∈ S from mem_sort _)
  unfold polygon
  cases e : S.sort (· ≤ ·) with
  | nil =>
    obtain ⟨x,hx⟩ := hS
    have z := (m x).mpr hx
    simp [e] at z
  | cons a bs =>
    rw [e] at h
    have M (x : ℝ) : x ∈ a :: bs ↔ x ∈ S := by rw [← e,m]
    refine ⟨chain_bounds hk H h,⟨fun x hx => chain_at F h ((M x).mpr hx),?_,?_,?_⟩⟩
    · intro u hu v hv uv gap t ut tv
      exact chain_segment F h ((M u).mpr hu) ((M v).mpr hv) uv
        (fun z hz => gap z ((M z).mp hz)) ut tv
    · intro u hu low t ht
      have l := low a ((M a).mp (by simp))
      rcases List.mem_cons.mp ((M u).mpr hu) with rfl|hu'
      · exact chain_left F h ht
      exact (not_lt.mpr l ((List.pairwise_cons.mp h).1 _ hu')).elim
    · intro u hu high t ht
      exact chain_last F h ((M u).mpr hu) (fun z hz => high z ((M z).mp hz)) ht
end Multi.Explicit
