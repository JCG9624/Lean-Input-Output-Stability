import LiftOZF
noncomputable section
namespace LiftCOP
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.OZF Finset
open DiscreteIQC.IO.Recovery
variable {d n : ℕ} {h : ℕ → ℝ} {k : ℝ}
theorem one_iff (M : Block n) : ValidD M 1 ↔ Certificate M := by
  rw [← cone_iff,← full_iff]
  constructor
  · intro hv y x hk
    let Z : Data n 1 := Matrix.of fun i _ => Sum.elim y x i
    have hg (σ : Perm n) : 0 ≤ gap (gram Z) σ := by
      rw [gap_sum,Fin.sum_univ_one,crossAtom]
      exact Dim.rearrange hk σ
    have p := hv (gram Z) ⟨gram_psd _,hg⟩ (gram_rank _)
    simp only [gram,Fin.sum_univ_one,paired] at p
    exact p
  intro hv W hw hr
  obtain ⟨Z,rfl⟩ := gram_factor hw.1 hr
  let y := fun i => ys Z i 0
  let x := fun i => xs Z i 0
  have g : K y x := by
    intro i j
    have z := hw.2 (Equiv.swap i j)
    have b (u v : Fin (n+1)) :
        Dim.border (xy (gram Z)) u v = anchor x u * anchor y v := by
      cases u using Fin.cases <;> cases v using Fin.cases <;>
        simp [x,y,xs,ys,Dim.border,xy,gram,outer]
    have e (σ : Perm n) : gap (gram Z) σ = Dim.B 1 (xy (gram Z)) σ := by
      simp [gap,Dim.B]
    rw [e,Dim.swap_B,Matrix.one_mul,b,b,b,b] at z
    linarith
  simp only [gram,Fin.sum_univ_one,paired]
  exact hv y x g

def PhysicalGain (h : ℕ → ℝ) (k : ℝ) (D : Set ℕ) :=
  ∃ g : ℝ, 0 < g ∧ ∀ d ∈ D, ∀ f : MapD d, Dim.Allowed k⁻¹ f →
  ∀ s : Signal (E d), ∀ T : ℕ,
    en (energy (E d)) (mem f s) T ≤ g * en (energy (E d)) (s - plant h (mem f s)) T

theorem rescale {a b c : ℝ} (hc : 0 < c) (eq : b*c = a)
    {f : MapD d} (hf : Dim.Allowed a f) : Dim.Allowed b (c • f) := by
  refine ⟨by simp [hf.1],?_⟩
  intro r s σ
  have z := mul_nonpos_of_nonneg_of_nonpos hc.le (hf.2 r s σ)
  unfold Dim.cost at z ⊢
  simpa only [Function.comp_apply,Pi.smul_apply,smul_smul,eq,Dim.edge,
    smul_eq_mul,mul_sum,mul_assoc] using z

theorem memScale (f : MapD d) (s : Signal (E d)) (N : ℕ) :
    en (energy (E d)) (mem (k • f) s) N = k^2 * en (energy (E d)) (mem f s) N := by
  have e : mem (k • f) s = k • mem f s := by rfl
  simp [e,en_eq_sum,norm_smul,mul_pow,mul_sum]

theorem plantScale (f : MapD d) (s : Signal (E d)) :
    plant h (mem (k • f) s) = plant (k • h) (mem f s) := by
  funext j
  ext i
  change conv h (k • ch (mem f s) i) j = conv (k • h) (ch (mem f s) i) j
  simp [conv_eval,mul_assoc,mul_left_comm]

theorem normalize (D : Set ℕ) (hk : 0 < k) :
    PhysicalGain h k D ↔ Stable (k • h) D := by
  constructor
  · rintro ⟨g,hg,hb⟩
    refine ⟨g/k^2,by positivity,?_⟩
    intro d hd f hf s T
    have e := hb d hd _ (rescale hk (inv_mul_cancel₀ hk.ne') hf) s T
    rw [memScale,plantScale] at e
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact (mul_comm _ _).le.trans e
  rintro ⟨g,hg,hb⟩
  refine ⟨k^2*g,by positivity,?_⟩
  intro d hd f hf s T
  have r := rescale (inv_pos.mpr hk) (one_mul k⁻¹) hf
  have e := mul_le_mul_of_nonneg_left (hb d hd _ r s T) (sq_nonneg k)
  rw [← memScale,← plantScale,smul_inv_smul₀ hk.ne',← mul_assoc] at e
  exact e

theorem fixed_iff (d : ℕ) (hk : 0 < k) (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖) :
    PhysicalGain h k {d} ↔ ∃ n : ℕ, 0 < n ∧ ∃ M : Block n, M.transpose = M ∧
      Cone M d ∧ Strict (k • h) M := by
  have hs : Summable fun i => ‖(k • h) i‖ := by simpa [norm_mul] using hh.mul_left ‖k‖
  rw [normalize _ hk,rank_iff _ (by simp [h0]) hs]
  simp

theorem scalar_iff (hk : 0 < k) (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖) :
    PhysicalGain h k {1} ↔ ∃ n : ℕ, 0 < n ∧ ∃ M : Block n, M.transpose = M ∧
      Certificate M ∧ Strict (k • h) M := by
  simp only [fixed_iff 1 hk h0 hh,cone_iff,one_iff]

theorem lifted_iff (hk : 0 < k) (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖) :
    PhysicalGain h k Set.univ ↔ OZFtest (k • h) := by
  have hs : Summable fun i => ‖(k • h) i‖ := by simpa [norm_mul] using hh.mul_left ‖k‖
  exact (normalize _ hk).trans (all_iff_ozf (by simp [h0]) hs)

/-- Quantitative contrapositive: failure of the FIR test violates a proposed
squared gain already on the chosen horizon, in dimension 2n. Unit slope. -/
theorem finite_witness (hh : Summable fun i => ‖h i‖) (no : ¬ OZFtest h)
    {g : ℝ} (hg : 0 < g) (hn : 0 < n)
    (ht : g * (∑ i : Fin n, tailMass h i.val ^ 2) ≤ (n:ℝ)/2) :
    ∃ (f : MapD (2*n)) (s : Fin n → Dim.V (2*n)), Dim.Allowed 1 f ∧
      g * (∑ j, sq ((fun i => s i j) - sectionMap h n (fun i => f (s i) j))) <
      ∑ j, sq (fun i => f (s i) j) := by
  have v : ¬ ValidD (P h n g) (2*n) := by
    intro a
    obtain ⟨b,hb,e⟩ := separateOZF hh a ⟨n/2,by positivity,fdi h hh hg ht⟩
    exact no ⟨n,hn,b,hb,mixDHD hb,(symbol_iff _).mp e⟩
  unfold ValidD at v
  push Not at v
  obtain ⟨f,hf,s,hs⟩ := v
  have eq (i : Fin (2*n)) : (fun j => f (s j) i) + (fun j => s j i - f (s j) i) =
      fun j => s j i := by funext j; simp
  simp only [value,eq,sum_sub_distrib,← mul_sum,sub_neg] at hs
  exact ⟨f,s,hf,hs⟩
end LiftCOP
