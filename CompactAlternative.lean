import CompactAtoms

/-! Restricted completely positive certificates. The count is the sum
of the two list lengths. Both lists are constructed without padding. -/
noncomputable section
namespace DiscreteIQC.IO.Recovery.Compact
open OZF Finset Filter
open scoped InnerProductSpace Matrix
variable {N : ℕ} {h : Sig} {S : Set Ω}

def Feasible (h : Sig) (N : ℕ) (S : Set Ω) :=
  ∃ c : CPDual h N, ∀ j, c.freq j ∈ S

def Small (h : Sig) (N : ℕ) (S : Set Ω) :=
  ∃ c : CPDual h N, (∀ j, c.freq j ∈ S) ∧
    c.atoms + c.bands ≤ budget N ∧ (∀ j, 0 < c.weight j) ∧ (∀ i, c.u i ≠ 0) ∧
    (∀ i, transfer (c.perm i) *ᵥ c.u i ≠ 0)

theorem incompatible (hp : Primal h N S) (hd : Feasible h N S) : False := by
  obtain ⟨M,_,hc,ε,he,hf⟩ := hp
  obtain ⟨c,hc'⟩ := hd
  have l := sum_nonneg (s:=univ) (fun i _ => hc (c.perm i) (c.u i) (c.nonneg i))
  rw [c.moment M] at l
  have r : (∑ k, c.weight k * density M (wave h N (c.freq k))) ≤ ∑ k, c.weight k * (-ε) :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hf _ (hc' k)) (c.pos k)
  rw [← sum_mul,c.prob,one_mul] at r
  exact (not_le_of_gt (neg_neg_of_pos he)) (l.trans r)

theorem pack (d : Dual h N) (hs : ∀ j, d.freq j ∈ S)
    (hb : d.atoms + d.bands ≤ budget N) (hp : ∀ j, 0 < d.weight j)
    (hn : ∀ j, Sum.elim (d.y j) (d.x j) ≠ (0 : Column N)) : Small h N S := by
  let σ := fun j => (common (d.graph j)).choose
  let u := fun j => Sum.elim (gaps (σ j) (d.y j)) (gaps (σ j) (d.x j))
  have hu (j) : 0 ≤ u j := by
    intro i
    obtain ⟨p,q⟩ := (common (d.graph j)).choose_spec
    cases i with
    | inl k => exact sub_nonneg.mpr (p k.castSucc_lt_succ.le)
    | inr k => exact sub_nonneg.mpr (q k.castSucc_lt_succ.le)
  have he (j) : transfer (σ j) *ᵥ u j = Sum.elim (d.y j) (d.x j) := by
    rw [transfer,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.zero_mulVec,add_zero,zero_add]
    change Sum.elim (OZF.lift (σ j) (gaps (σ j) (d.y j)))
      (OZF.lift (σ j) (gaps (σ j) (d.x j))) = _
    rw [reconstruct,reconstruct]
  refine ⟨⟨d.atoms,σ,u,hu,d.bands,d.freq,d.weight,d.pos,d.prob,?_⟩,hs,hb,hp,?_,?_⟩
  · intro M
    rw [← d.moment]
    apply sum_congr rfl
    intro j _
    rw [OZF.congruence]
    change full M (OZF.lift (σ j) (gaps (σ j) (d.y j)))
      (OZF.lift (σ j) (gaps (σ j) (d.x j))) = _
    rw [reconstruct,reconstruct]
  · intro i h0
    apply hn i
    change u i = 0 at h0
    rw [← he,h0,Matrix.mulVec_zero]
  intro i
  change transfer (σ i) *ᵥ u i ≠ 0
  rw [he]
  exact hn i

theorem split_on (hs : S.Nonempty) {a : Moment N} (ha : a ∈ family h N S) {w : ℝ} (hw : 0 < w) :
    ∃ (z : Column N) (ω : Ω) (b : ℝ), ω ∈ S ∧ graphOK z ∧ (b ≠ 0 → z = 0) ∧ 0 ≤ b ∧
      (b = 0 → z ≠ 0) ∧ w • a = outer z - b • spec h N ω := by
  rcases ha with ⟨z,⟨hz,hg⟩,rfl⟩|⟨ω,hω,rfl⟩
  · refine ⟨Real.sqrt w • z,hs.choose,0,hs.choose_spec,graph_scale hg _,fun h => (h rfl).elim,le_rfl,?_,?_⟩
    · intro _
      apply smul_ne_zero (Real.sqrt_pos.mpr hw).ne'
      intro e
      simp [e] at hz
    rw [outer_scale,Real.sq_sqrt hw.le,zero_smul,sub_zero]
  refine ⟨0,ω,w,hω,?_,fun _ => rfl,hw.le,fun e => (hw.ne' e).elim,?_⟩
  · have eq (k : Fin (N+1)) : anchor (fun _ => 0 : Vec N) k = 0 := by
      cases k using Fin.cases <;> simp
    intro i j
    change 0 ≤ (anchor (0 : Vec N) i-anchor 0 j)*(anchor (0 : Vec N) i-anchor 0 j)
    simp [show (0 : Vec N) = fun _ => 0 from rfl,eq]
  rw [show outer (0 : Column N) = 0 by ext; simp [outer],zero_sub,smul_neg]

theorem compress (hS : S.Nonempty) (hz : (0 : Moment N) ∈ convexHull ℝ (family h N S)) :
    Small h N S := by
  obtain ⟨n,hcount,w,a,hw,hs,ha,he⟩ := short_mix hz
  choose z ω b hω hg hnull hb hn eq using fun i => split_on hS (ha i) (hw i)
  have bal : ∑ i, outer (z i) = ∑ i, b i • spec h N (ω i) := by
    simp_rw [eq] at he
    rw [sum_sub_distrib] at he; exact sub_eq_zero.mp he
  let B := ∑ i, b i
  have hp : 0 < B := by
    by_contra! hle
    have zero : ∀ i, b i = 0 := fun i => le_antisymm
      ((single_le_sum (fun j _ => hb j) (mem_univ i)).trans hle) (hb i)
    simp only [zero,zero_smul,sum_const_zero] at bal
    obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j, w j) ≠ 0 by rw [hs]; norm_num)
    apply hn i (zero i)
    funext k
    have diag := congrFun bal (k,k)
    rw [Finset.sum_apply] at diag
    change (∑ j, z j k * z j k) = 0 at diag
    have l := single_le_sum (f:=fun j => z j k*z j k)
      (fun j _ => mul_self_nonneg _) (mem_univ i)
    change z i k = 0
    nlinarith
  let c := Real.sqrt B⁻¹
  let Z := fun i => c • z i
  let p := fun i => b i = 0
  let I := {i // p i}
  let J := {i // ¬p i}
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  have cnt : Fintype.card I + Fintype.card J ≤ budget N := by
    have h := Fintype.card_congr (Equiv.sumCompl p)
    rw [Fintype.card_sum,Fintype.card_fin] at h
    exact h.le.trans hcount
  have left {V : Type} [AddCommMonoid V] (g : Fin n → V)
      (zero : ∀ i, ¬p i → g i = 0) : ∑ i, g (e i).val = ∑ i, g i := by
    rw [e.sum_comp (fun i : I => g i.val),← Fintype.sum_subtype_add_sum_subtype p]
    simp [show ∀ j : J, g j.val = 0 from fun j => zero _ j.property]
    rfl
  have right {V : Type} [AddCommMonoid V] (g : Fin n → V)
      (zero : ∀ i, p i → g i = 0) : ∑ i, g (f i).val = ∑ i, g i := by
    rw [f.sum_comp (fun i : J => g i.val),← Fintype.sum_subtype_add_sum_subtype p]
    simp [show ∀ j : I, g j.val = 0 from fun j => zero _ j.property]
    rfl
  have l : ∑ i, outer (Z (e i).val) = B⁻¹ • ∑ i, outer (z i) := by
    rw [left (fun i => outer (Z i)) (by
      intro i hi
      simp [Z,hnull i hi,show outer (0 : Column N) = 0 by ext;simp [outer]])]
    simp only [Z,outer_scale,show c^2 = B⁻¹ from Real.sq_sqrt (by positivity),smul_sum]
  have r : ∑ j, (B⁻¹*b (f j).val) • spec h N (ω (f j).val) =
      B⁻¹ • ∑ i, b i • spec h N (ω i) := by
    rw [right (fun i => (B⁻¹*b i) • spec h N (ω i)) (by
      intro i hi; change b i = 0 at hi; simp [hi])]
    simp only [smul_sum,mul_smul]
  have hm := l.trans ((congrArg (fun t : Moment N => B⁻¹ • t) bal).trans r.symm)
  have prob : ∑ j, B⁻¹*b (f j).val = 1 := by
    rw [← mul_sum,right b (fun _ hi => hi)]
    exact inv_mul_cancel₀ hp.ne'
  have pos (j) : 0 < B⁻¹*b (f j).val :=
    mul_pos (inv_pos.mpr hp) (lt_of_le_of_ne (hb _) (Ne.symm (f j).property))
  refine pack ⟨Fintype.card I,fun i => Z (e i).val ∘ Sum.inl,fun i => Z (e i).val ∘ Sum.inr,
    fun i => graph_scale (hg _) _,Fintype.card J,fun j => ω (f j).val,
    fun j => B⁻¹*b (f j).val,fun j => (pos j).le,prob,?_⟩
    (fun j => hω _) cnt pos ?_
  · intro M
    have val := congrArg (pairing M) hm
    simp only [map_sum,map_smul,smul_eq_mul,paired_spec,paired] at val
    exact val
  intro i
  change Sum.elim (Z (e i).val ∘ Sum.inl) (Z (e i).val ∘ Sum.inr) ≠ (0 : Column N)
  rw [show Sum.elim (Z (e i).val ∘ Sum.inl) (Z (e i).val ∘ Sum.inr) = Z (e i).val by
    funext j;cases j <;> rfl]
  exact smul_ne_zero (Real.sqrt_pos.mpr (inv_pos.mpr hp)).ne' (hn _ (e i).property)

end DiscreteIQC.IO.Recovery.Compact
