import StabilityProofs.Peak.Action
import StabilityProofs.Peak.FinitePeak
noncomputable section
namespace Peak
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery DiscreteIQC.OZF Finset Filter
open scoped Topology
set_option maxHeartbeats 1500000
variable {h s y : Sig}

def impulse (i : ℕ) : ℝ := if i = 0 then 1 else 0
def StableInverse (A : Sig) := ∃ F : Sig, (Summable fun k => ‖F k‖) ∧ conv F A = impulse

theorem firSum {r : ℕ} (e : Ends h (r+1)) : Summable fun k => ‖h k‖ :=
  summable_of_ne_finset_zero (s:=range (r+1)) fun i hi => by
    rw [e i (not_lt.mp (mt mem_range.mpr hi)),norm_zero]
theorem firAct {r : ℕ} (e : Ends h (r+1)) (s : Sig) (i) :
    act h s i = part h s i (r+1) := by
  exact tsum_eq_sum fun j hj => by rw [e j (not_lt.mp (mt mem_range.mpr hj)),zero_mul]

theorem cancel {A : Sig} (ha : Summable fun k => ‖A k‖) (inv : StableInverse A)
    {C D : ℝ} (bs : ∀ i, |s i| ≤ C) (by' : ∀ i, |y i| ≤ D)
    (eq : act A s = act A y) : s = y := by
  obtain ⟨F,hf,u⟩ := inv
  have a (v : Sig) : act impulse v = v := by
    funext i
    unfold act
    rw [tsum_eq_single 0]
    · simp [impulse]
    intro b hb; simp [impulse,hb]
  have e := congrArg (act F) eq
  rwa [act_conv hf ha bs,act_conv hf ha by',u,a,a] at e

/-- The first r chronological samples carry no recurrence constraints. -/
def RecWindow (A B : Sig) (r N : ℕ) := ∃ u v : Vec (N+1), Samples u v ∧
  ∀ i : ℕ, i+r ≤ N → part A (pad u) i (r+1) = part B (pad v) i (r+1)

variable {A B : Sig} {r : ℕ}
theorem rec_past (ea : Ends A (r+1)) (eb : Ends B (r+1)) :
    (∀ N, RecWindow A B r N) ↔ ∃ p : Pair, Box p ∧ act A p.1 = act B p.2 := by
  constructor
  · intro w
    choose u v b eq using w
    let p : ℕ → Pair := fun N => (pad (u N),pad (v N))
    have k (n) : Box (p n) := padBox (b n)
    obtain ⟨z,hz,f,hf,ht⟩ := extractBox p fun n =>
      ⟨(k n).1,(k n).2.1,fun i => ((k n).2.2 i).trans (le_add_of_nonneg_right (eps_pos n).le)⟩
    refine ⟨z,hz,funext fun i => ?_⟩
    rw [firAct ea,firAct eb]
    have l := part_lim ((continuous_fst.tendsto _).comp ht) A i (r+1)
    have d := part_lim ((continuous_snd.tendsto _).comp ht) B i (r+1)
    exact tendsto_nhds_unique (l.congr' ((hf.tendsto_atTop.eventually
      (eventually_ge_atTop (i+r))).mono fun n hn => eq (f n) i hn)) d
  rintro ⟨p,b,e⟩ N
  refine ⟨_,_,takeBox b N,fun i hi => ?_⟩
  rw [takePart _ _ _ _ _ (by omega),takePart _ _ _ _ _ (by omega),← firAct ea,← firAct eb,e]

theorem recurrence_past (hh : Summable fun j => ‖h j‖)
    (ea : Ends A (r+1)) (eb : Ends B (r+1)) (inv : StableInverse A)
    (tr : conv A h = B) : Past h ↔ ∀ N, RecWindow A B r N := by
  rw [act_iff hh,rec_past ea eb]
  have e {p : Pair} (b : Box p) : act A (act h p.2) = act B p.2 := by
    rw [act_conv (firSum ea) hh (fun j => (coord (b.2.1.1 j)).trans (b.2.2 j)),tr]
  constructor
  · rintro ⟨p,b,d⟩
    exact ⟨p,b,by rw [d,e b]⟩
  rintro ⟨p,b,d⟩
  have bd (i) : |act h p.2 i| ≤ mass h 0 := by
    simpa [part] using actError hh (fun j => (coord (b.2.1.1 j)).trans (b.2.2 j)) i 0
  exact ⟨p,b,cancel (firSum ea) inv b.2.2 bd (d.trans (e b).symm)⟩

theorem rational_iff {κ : ℝ} (hk : 0 < κ) (hh : Summable fun k => ‖h k‖)
    (ea : Ends A (r+1)) (eb : Ends B (r+1)) (inv : StableInverse A) (tr : conv A h = B) :
    Physical h κ ↔ ∃ N, ¬ RecWindow A (κ • B) r N := by
  have e : Ends (κ • B) (r+1) := fun i hi => by simp [eb i hi]
  have t : conv A (κ • h) = κ • B := by rw [map_smul,tr]
  rw [IO.normalize h hk,← gain_iff (scaled hh),gain_past (scaled hh),
    recurrence_past (scaled hh) ea e inv t,not_forall]

theorem shorter {m n : ℕ} (l : m ≤ n) (w : RecWindow A B r n) : RecWindow A B r m := by
  obtain ⟨u,v,b,eq⟩ := w
  refine ⟨_,_,takeBox (padBox b) m,fun i hi => ?_⟩
  rw [takePart _ _ _ _ _ (by omega),takePart _ _ _ _ _ (by omega)]
  exact eq i (hi.trans l)
end Peak
