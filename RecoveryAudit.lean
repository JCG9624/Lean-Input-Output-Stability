import InputOutput.DiscreteTime.RecoveryExample

open DiscreteIQC.IO.Recovery
#print Dual
#print UnboundedDual
#check recover
#print axioms extract
#print axioms grow
#print axioms chain
#print axioms interpolate
#print axioms recover
#print CPDual
#check recoverCP
#print axioms dual_iff_cp
#print axioms recoverCP
#print axioms delayCP
#check recoverCP (κ:=1) one_pos (by rfl : unitDelay 0 = 0) delaySummable delayCP
