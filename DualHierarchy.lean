import DualProjection

/-! Window hierarchy of the scalar completely positive dual. -/
noncomputable section
namespace DiscreteIQC.IO.Recovery
variable {M N : ℕ} {h : Sig}

/-- Project a CP certificate onto the last M samples of the window. -/
def CPDual.shorten (c : CPDual h N) (le : M ≤ N) : CPDual h M :=
  (c.toDual.shorten le).encodeCP

theorem CPDual.spectral_data (c : CPDual h N) (le : M ≤ N) :
    (c.shorten le).atoms = c.atoms ∧ (c.shorten le).bands = c.bands ∧
    (c.shorten le).freq = c.freq ∧ (c.shorten le).weight = c.weight :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- No regularity or summability hypothesis is needed for projection. -/
theorem dual_antitone (le : M ≤ N) :
    Nonempty (CPDual h N) → Nonempty (CPDual h M) :=
  fun ⟨c⟩ => ⟨c.shorten le⟩

def OnSet (h : Sig) (S : Set Ω) (N : ℕ) :=
  ∃ c : CPDual h N, ∀ j, c.freq j ∈ S

theorem onSet_antitone {S : Set Ω} (le : M ≤ N) :
    OnSet h S N → OnSet h S M :=
  fun ⟨c,hc⟩ => ⟨c.shorten le,hc⟩

theorem primal_mono (hh : Summable fun i => ‖h i‖) (le : M ≤ N) :
    WindowTest h M → WindowTest h N := by
  intro u
  by_contra hn
  exact ((window_iff hh).mpr (dual_antitone le ((window_iff hh).mp hn))) u

theorem arbitrarilyLarge_iff_all :
    ArbitrarilyLarge h ↔ ∀ M, Nonempty (CPDual h M) := by
  constructor
  · intro big m
    obtain ⟨n,le,c⟩ := big m
    exact dual_antitone le c
  exact fun all m => ⟨m,le_rfl,all m⟩

end DiscreteIQC.IO.Recovery

namespace DiscreteIQC.IO.Grid
open Recovery Periodic
variable {M N p : ℕ} {h : Sig} {k : ℝ}

/-- The frequency grid is fixed while the time window shrinks. -/
theorem supported_antitone (le : M ≤ N) :
    Supported h p N → Supported h p M :=
  fun ⟨c,b⟩ => ⟨c.shorten le,b⟩

/-- Express the hierarchy directly as nested sets of positive slopes. -/
def dualSlopes (h : Sig) (p N : ℕ) : Set ℝ :=
  {k | 0 < k ∧ Supported (k • h) p N}

theorem slopes_antitone (h : Sig) (p : ℕ) : Antitone (dualSlopes h p) :=
  fun _ _ le _ hk => ⟨hk.1,supported_antitone le hk.2⟩

variable [NeZero p] (hh : Summable fun i => ‖h i‖)

include hh in
/-- Stabilisation of feasibility, without identifying certificate spaces. -/
theorem finite_convergence (le : p ≤ N) :
    Supported h p N ↔ Supported h p p :=
  ⟨supported_antitone le, fun d => all_windows hh (extract_orbit hh d) N⟩

theorem beyond_orbit (le : p ≤ N) :
    Supported h p N ↔ Orbit h hh p :=
  (finite_convergence hh le).trans (supported_iff hh)

theorem beyond_solution (hk : 0 < k) (le : p ≤ N) :
    Supported (k • h) p N ↔ Solution h hh p k :=
  (finite_convergence (scaled h hh k) le).trans (theorem6 hh hk)

theorem beyond_graph (hk : 0 < k) (le : p ≤ N) :
    Supported (k • h) p N ↔ Graph h hh p k :=
  (finite_convergence (scaled h hh k) le).trans (theorem6_full hh hk).1

include hh in
theorem beyond_all (le : p ≤ N) :
    Supported h p N ↔ ∀ M, Supported h p M :=
  ⟨fun c => all_windows hh ((beyond_orbit hh le).mp c),fun c => c N⟩

include hh in
theorem slopes_stabilise (le : p ≤ N) :
    dualSlopes h p N = dualSlopes h p p := by
  ext t
  exact and_congr_right fun _ => finite_convergence (scaled h hh t) le

theorem slopes_exact (le : p ≤ N) :
    dualSlopes h p N = {t | 0 < t ∧ Solution h hh p t} := by
  ext t
  exact and_congr_right fun ht => beyond_solution hh ht le

include hh in
theorem beyond_upper (hk : 0 < k) (h0 : h 0 = 0) (le : p ≤ N)
    (c : Supported (k • h) p N) : kAS h ≤ k :=
  upper hh hk h0 (supported_antitone le c : Supported (k • h) p p)

end DiscreteIQC.IO.Grid
