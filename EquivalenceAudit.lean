import InputOutput.DiscreteTime.COPEquivalence
import InputOutput.DiscreteTime.RecoveryExample
open DiscreteIQC.IO.Recovery

#print WindowTest
#print Witness
#check window_iff
#check equivalence
#print axioms compact_hull
#print axioms of_zero
#print axioms separate
#print axioms window_iff
#print axioms WindowTest.test
#print axioms Witness.no_gain
#print axioms equivalence

example : ¬ DiscreteIQC.IO.Test unitDelay := by
  have t := (equivalence (κ:=1) one_pos (by rfl : unitDelay 0 = 0) delaySummable).1.mpr delayCP
  simpa using t

example : ¬ DiscreteIQC.IO.Physical unitDelay 1 :=
  ((equivalence (κ:=1) one_pos (by rfl : unitDelay 0 = 0) delaySummable).2.1.mp delayCP).no_gain one_pos rfl

#check witness_iff
#check periodic_iff
#print axioms witness_iff
#print axioms periodic_iff
