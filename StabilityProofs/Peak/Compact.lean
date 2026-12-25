import StabilityProofs.Peak.Base
noncomputable section
namespace Peak
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset Filter
open scoped Topology
set_option maxHeartbeats 1500000
variable {h s y : Sig}
def eps (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
theorem eps_pos (n) : 0 < eps n := by unfold eps; positivity
theorem eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem extractBox (p : ℕ → Pair)
    (hp : ∀ n, (p n).1 0 = 1 ∧ Graph (p n).1 (p n).2 ∧ ∀ i, |(p n).1 i| ≤ 1+eps n) :
    ∃ z : Pair, Box z ∧ ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (p ∘ f) atTop (𝓝 z) := by
  let c : Sig := fun _ => 2
  have hc : IsCompact (Set.Icc (-c) c) := isCompact_Icc
  have H (n) : p n ∈ Set.Icc (-c) c ×ˢ Set.Icc (-c) c := by
    have b (i) : |(p n).1 i| ≤ 2 := by
      have e : eps n ≤ 1 := by
        unfold eps; rw [div_le_iff₀ (by positivity)]; simp
      linarith [(hp n).2.2 i]
    have d (i) := (coord ((hp n).2.1.1 i)).trans (b i)
    exact ⟨⟨fun i => (abs_le.mp (b i)).1,fun i => (abs_le.mp (b i)).2⟩,
      ⟨fun i => (abs_le.mp (d i)).1,fun i => (abs_le.mp (d i)).2⟩⟩
  obtain ⟨z,_,f,hf,ht⟩ := (hc.prod hc).tendsto_subseq H
  have a (i : ℕ) := tendsto_pi_nhds.mp (continuous_fst.tendsto _ |>.comp ht) i
  have b (i : ℕ) := tendsto_pi_nhds.mp (continuous_snd.tendsto _ |>.comp ht) i
  refine ⟨z,⟨?_,⟨?_,?_⟩,?_⟩,f,hf,ht⟩
  · exact tendsto_nhds_unique (a 0) ((tendsto_const_nhds (x:=(1:ℝ))).congr (
      fun n => (hp (f n)).1.symm))
  · intro i
    exact ge_of_tendsto ((b i).mul ((a i).sub (b i))) (Eventually.of_forall
      fun n => (hp (f n)).2.1.1 i)
  · intro i j
    exact ge_of_tendsto (((b i).sub (b j)).mul (((a i).sub (b i)).sub ((a j).sub (b j))))
      (Eventually.of_forall fun n => (hp (f n)).2.1.2 i j)
  intro i
  simpa using le_of_tendsto_of_tendsto' (a i).abs
    (tendsto_const_nhds (x := (1:ℝ)) |>.add (eps_lim.comp hf.tendsto_atTop))
    (fun n => (hp (f n)).2.2 i)

theorem part_lim {p : ℕ → Sig} (hp : Tendsto p atTop (𝓝 y)) (h : Sig) (i m : ℕ) :
    Tendsto (fun n => part h (p n) i m) atTop (𝓝 (part h y i m)) := by
  unfold part
  exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (tendsto_pi_nhds.mp hp _)

theorem compactPast (hp : ∀ n, ∃ p, Approx h n (eps n) p) : Past h := by
  choose p hp using hp
  obtain ⟨z,b,f,hf,ht⟩ := extractBox p (fun n =>
    ⟨(hp n).1,(hp n).2.1,(hp n).2.2.1⟩)
  refine ⟨z,b,fun i m => ?_⟩
  have l := ((tendsto_pi_nhds.mp (continuous_fst.tendsto _ |>.comp ht) i).sub (part_lim (continuous_snd.tendsto _ |>.comp ht) h i m)).abs
  have a := eps_lim.comp hf.tendsto_atTop
  have r := ((tendsto_const_nhds (x:=mass h m)).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add a)).add a
  simpa using le_of_tendsto_of_tendsto l r
    ((hf.tendsto_atTop.eventually (eventually_ge_atTop (i+m))).mono
      fun n hn => (hp (f n)).2.2.2 i m hn)
end Peak
