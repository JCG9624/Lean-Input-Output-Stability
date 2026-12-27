import Theorem6Explicit

/-! Finite assignment inequalities give node potentials. Paths may start at
any label (equivalent to a new source with zero-weight edges). -/
noncomputable section
namespace Dim
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] (w : I → I → ℝ)
def cost (σ : Equiv.Perm I) := ∑ i, w i (σ i)
inductive Path : Finset I → I → ℝ → Prop
| start (i) : Path {i} i 0
| step {s i r} (p : Path s i r) (j : I) (fresh : j ∉ s) :
    Path (insert j s) j (r + w i j)

variable {w} {s : Finset I} {i j : I} {r : ℝ}

omit [Fintype I] in
theorem Path.last (h : Path w s i r) : i ∈ s := by
  cases h <;> simp

def Closed (w : I → I → ℝ) (s : Finset I) (i j : I) (r : ℝ) :=
  ∃ σ : Equiv.Perm I, σ i = j ∧ (∀ a ∉ s, σ a = a) ∧ cost w σ = r + w i j

variable (z : ∀ i, w i i = 0)
include z
omit [DecidableEq I] in
theorem single (i : I) (_hi : i ∈ s) : Closed w s i i 0 := by
  exact ⟨1,rfl,fun _ _ => rfl,by simp [cost,z]⟩

theorem append {b : I} (h : Closed w s i b r) (hi : i ∈ s) (hj : j ∉ s) :
    Closed w (insert j s) j b (r + w i j) := by
  obtain ⟨σ,e,f,c⟩ := h
  have ij : i ≠ j := by rintro rfl; contradiction
  let τ := σ * Equiv.swap i j
  have ti : τ i = j := by simp [τ,f j hj]
  have tj : τ j = b := by simp [τ,e]
  refine ⟨τ,tj,?_,?_⟩
  · intro a ha
    simp only [mem_insert,not_or] at ha
    have ai : a ≠ i := by rintro rfl; exact ha.2 hi
    simp [τ,Equiv.swap_apply_of_ne_of_ne ai ha.1,f a ha.2]
  have d (a : I) : w a (τ a) - w a (σ a) =
      (if a=i then w i j - w i b else 0) + (if a=j then w j b else 0) := by
    by_cases u : a=i
    · subst a; simp [ti,e,ij]
    by_cases v : a=j
    · subst a; simp [tj,f j hj,z,u]
    simp [τ,Equiv.swap_apply_of_ne_of_ne u v,u,v]
  have b' := sum_congr (s₁:=univ) rfl (fun a _ => d a)
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at b'
  unfold cost at *
  linarith

theorem Path.close (h : Path w s i r) : ∃ b, Closed w s i b r := by
  induction h with
  | start i => exact ⟨i,single z i (by simp)⟩
  | step p j hj ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b,append z hb p.last hj⟩

theorem Path.cut (h : Path w s i r) (hj : j ∈ s) :
    ∃ t a, Path w t j a ∧ Closed w s i j (r-a) := by
  induction h with
  | start i =>
    simp at hj; subst j
    exact ⟨_,_,Path.start i,by simpa using (single z i (s:={i}) (by simp))⟩
  | @step s i r p k hk ih =>
    rcases mem_insert.mp hj with eq|m
    · subst j
      exact ⟨_,_,p.step k hk,by rw [sub_self];exact single z k (by simp)⟩
    obtain ⟨t,a,q,g⟩ := ih m
    exact ⟨t,a,q,by rw [show r+w i k-a=r-a+w i k by ring]; exact append z g p.last hk⟩

theorem potentials (bound : ∀ σ, cost w σ ≤ 0) :
    ∃ b : I → ℝ, ∀ i j, b i + w i j ≤ b j := by
  let A (i : I) := {r : ℝ | ∃ s, Path w s i r}
  have finite (i) : (A i).Finite := by
    apply (Set.finite_range (fun σ : Equiv.Perm I => cost w σ - w i (σ i))).subset
    rintro r ⟨s,p⟩
    obtain ⟨j,σ,e,_,c⟩ := Path.close z p
    exact ⟨σ,by dsimp; rw [e,c,add_sub_cancel_right]⟩
  classical
  have best (i) : ∃ b ∈ A i, ∀ a ∈ A i, a ≤ b := by
    have nz : (finite i).toFinset.Nonempty := ⟨0,(finite i).mem_toFinset.mpr ⟨_,Path.start i⟩⟩
    simpa using (finite i).toFinset.exists_max_image id nz
  choose b hb le using best
  refine ⟨b,fun i j => ?_⟩
  obtain ⟨s,p⟩ := hb i
  by_cases m : j ∈ s
  · obtain ⟨t,a,q,σ,_,_,e⟩ := Path.cut z p m
    linarith [bound σ,le j a ⟨t,q⟩]
  exact le j _ ⟨_,p.step j m⟩
end Dim
