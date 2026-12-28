import LiftAtoms
noncomputable section
namespace LiftCOP
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.OZF Finset
open DiscreteIQC.IO.Recovery
open scoped ComplexConjugate
variable {n : ℕ} {h : ℕ → ℝ}

theorem disjoint {M : Block n} (valid : ValidD M (2*n)) (st : Strict h M) :
    Disjoint (convexHull ℝ (Set.range (fun ω => feature n (spec h n ω)))) (Set.Ici 0) := by
  rw [Set.disjoint_left]
  rintro v hv hv0
  obtain ⟨r,_,a,z,ha,hs,hz,e⟩ := finite_mix hv
  choose θ eq using hz
  let W := ∑ i, a i • spec h n (θ i)
  have ps : (mat W).PosSemidef := by
    have u : mat W = ∑ i, a i • mat (spec h n (θ i)) := by
      ext i j; simp [mat,W,Finset.sum_apply,Matrix.sum_apply]
    rw [u]
    exact Matrix.posSemidef_sum _ fun i _ => (specPSD _).smul (ha i).le
  have f : feature n W = v := by
    rw [← e]
    funext σ
    simp only [feature,W,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
    exact sum_congr rfl fun i _ => congrArg (fun x : Perm n → ℝ => a i • x σ) (eq i)
  have p := (cone_iff _).mpr valid W ⟨ps,by rw [← feat_eq ps,f]; exact hv0⟩
    (by simpa [Idx,two_mul] using Matrix.rank_le_card_width (mat W))
  obtain ⟨ε,he,neg⟩ := st
  have bd (i : Fin r) : pairing M (spec h n (θ i)) ≤ -ε := by
    rw [paired_spec]
    simpa only [Recovery.wave,norm_one,one_pow,mul_one] using neg (θ i) 1
  have l := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (bd i) (ha i).le
  rw [← sum_mul,hs,one_mul] at l
  simp only [W,map_sum,map_smul,smul_eq_mul] at p
  linarith

theorem separateOZF (hh : Summable fun i => ‖h i‖)
    {M : Block n} (v : ValidD M (2*n)) (st : Strict h M) :
    ∃ a : Perm n → ℝ, (∀ σ, 0 ≤ a σ) ∧ Strict h (ozfBlock (mix a)) := by
  classical
  obtain ⟨f,u,w,fl,uw,fr⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) (compact_hull (isCompact_range (contFeat hh)))
    (convex_Ici _) isClosed_Ici (disjoint v st)
  have w0 : w < 0 := by simpa using fr 0 (show (0 : Perm n → ℝ) ≤ 0 from le_rfl)
  let b := Pi.basisFun ℝ (Perm n)
  let a := fun σ => f (b σ)
  have ha (σ : Perm n) : 0 ≤ a σ := by
    by_contra! bad
    have hb : 0 ≤ b σ := by
      intro j
      simp [b,Pi.basisFun_apply,Pi.single_apply]
      split <;> norm_num
    have nv := fr ((w / a σ) • b σ) (smul_nonneg (div_nonneg_of_nonpos w0.le bad.le) hb)
    rw [map_smul,smul_eq_mul] at nv
    change w < w / a σ * a σ at nv
    rw [div_mul_cancel₀ _ bad.ne] at nv
    exact lt_irrefl _ nv
  refine ⟨a,ha,-u,by linarith,fun ω x => ?_⟩
  have bd := fl _ (subset_convexHull ℝ _ (Set.mem_range_self ω))
  have rep (z : Perm n → ℝ) : f z = ∑ σ, a σ * z σ := by
    have e := congrArg f (b.sum_repr z)
    simpa only [map_sum,map_smul,b,Pi.basisFun_repr,smul_eq_mul,a,mul_comm] using e.symm
  rw [rep,feat_eq (specPSD ω)] at bd
  rw [wave_scale,neg_neg,← paired_spec,pairMix (specPSD ω)]
  exact mul_le_mul_of_nonneg_right bd.le (sq_nonneg _)

def OZFtest (h : ℕ → ℝ) := ∃ n : ℕ, 0 < n ∧ ∃ a : Perm n → ℝ, (∀ σ, 0 ≤ a σ) ∧
  DHD (mix a) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ ω, ε ≤
  (conj (1 - H h ω 1) * symbol (delays n) (mix a) ω).re

theorem symbol_iff (M : Mat n) : Strict h (ozfBlock M) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ ω, ε ≤ (conj (1 - H h ω 1) * symbol (delays n) M ω).re := by
  have eq (ω : Ω) : (conj (H h ω 1 - 1) * symbol (delays n) M ω).re =
      -(conj (1 - H h ω 1) * symbol (delays n) M ω).re := by
    rw [← neg_sub 1 (H h ω 1),map_neg,neg_mul,Complex.neg_re]
  constructor
  · rintro ⟨ε,he,b⟩
    refine ⟨ε,he,fun ω => ?_⟩
    have u := b ω 1
    rw [graph_density,eq,norm_one,one_pow,mul_one,mul_one] at u
    exact neg_le_neg_iff.mp u
  rintro ⟨ε,he,b⟩
  refine ⟨ε,he,fun ω x => ?_⟩
  rw [graph_density,eq]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (b ω)) (sq_nonneg _)

theorem all_iff_ozf (h0 : h 0 = 0) (hh : Summable fun i => ‖h i‖) :
    Stable h Set.univ ↔ OZFtest h := by
  rw [uniform_iff _ h0 hh]
  constructor
  · rintro ⟨n,hn,M,_,v,st⟩
    obtain ⟨a,ha,b⟩ := separateOZF hh (v (2*n) trivial) st
    exact ⟨n,hn,a,ha,mixDHD ha,(symbol_iff _).mp b⟩
  rintro ⟨n,hn,a,ha,_,b⟩
  refine ⟨n,hn,ozfBlock (mix a),?_,fun d _ => mixValid ha d,(symbol_iff _).mpr b⟩
  simp [ozfBlock,Matrix.fromBlocks_transpose]
end LiftCOP
