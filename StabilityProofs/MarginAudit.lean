import StabilityProofs.COPMargin

open Andrey

#print Andrey.Slope
#print Andrey.den
#print Andrey.num
#print Andrey.Plant
#print Andrey.Loop
#print Andrey.Stable
#print Andrey.ramp
#print Andrey.drive
#print Andrey.impulse
#check Andrey.nineSample
#check Andrey.uniform_gap
#check Andrey.unique
#check Andrey.prefix_bound
#check Andrey.actual
#check Andrey.output_growth
#check Andrey.exact_margin
#check Andrey.pointwise_margin
#check Andrey.supremum_margin
#check Andrey.transfer_iff
#check Andrey.physical_margin
#check Andrey.cop_margin
#check Andrey.dual_margin
#check Andrey.all_windows_margin
#check Andrey.decaying_witness_margin

example : Stable (2147/1000) := decimal_stable
example : ¬ Stable (73/34) := endpoint_unstable
example : DiscreteIQC.IO.Test ((2147/1000 : ℝ) • impulse) :=
  (cop_margin (by norm_num : (0:ℝ) < 2147/1000)).mpr (by norm_num)
example : ∀ n : ℕ, 0 < n →
    Nonempty (DiscreteIQC.IO.Recovery.CPDual ((73/34:ℝ) • impulse) n) :=
  (all_windows_margin (by norm_num : (0:ℝ) < 73/34)).mpr le_rfl

#print axioms Andrey.nineSample
#print axioms Andrey.uniform_gap
#print axioms Andrey.unique
#print axioms Andrey.prefix_bound
#print axioms Andrey.subcritical
#print axioms Andrey.actual
#print axioms Andrey.output_unbounded
#print axioms Andrey.endpoint
#print axioms Andrey.exact_margin
#print axioms Andrey.pointwise_margin
#print axioms Andrey.supremum_margin
#print axioms Andrey.transfer_iff
#print axioms Andrey.summable_impulse
#print axioms Andrey.physical_margin
#print axioms Andrey.cop_margin
#print axioms Andrey.dual_margin
#print axioms Andrey.all_windows_margin
#print axioms Andrey.decaying_witness_margin
