# Separation, exact duality and one destabilising function

The main theorem is [DiscreteIQC.IO.Recovery.equivalence](InputOutput/DiscreteTime/COPEquivalence.lean).
For real scalar positive feedback from rest, assume κ > 0, h(0) = 0 and
an absolutely summable impulse response. The following statements are equivalent.

1. No positive finite window has a strict full COP test for κG.
2. Exact CP duals for κG exist at arbitrarily large window lengths.
3. One origin-preserving scalar function with all incremental slopes in
   [0,κ] and one finite-energy disturbance give an infinite-energy output.
4. There is no uniform finite prefix gain for the slope class.
5. Exact CP duals exist at every positive window length.

The theorem uses the stronger witness in which the function is continuous,
bounded in absolute value by κ, and the output tends to zero.
`witness_iff` proves equivalence with statement 3 as written.
`periodic_iff` relates the same witness to the earlier approximate periodic
condition. It does not require the recovered function to have a periodic orbit.
A CP certificate at one window alone only excludes a test at that length.

## Fixed-window proof

For each N, use coordinates w = y/κ and x = s − w. The plant is κG.
A graph column z = (w,x) satisfies the pairwise ordering inequalities including
the origin. Its moment is the real array zzᵀ. In the frequency domain the
column is (v,(κH−1)v), where v is the vector of unit complex phases in
chronological order. Its moment R is the real part of its Hermitian outer product.

The [moment set](InputOutput/DiscreteTime/COPMoments.lean) consists of
the graph moments with ‖z‖ = 1 together with the *negatives* of all frequency
moments. The norm here is the finite function-space norm. It need not be
Euclidean. Absolute summability gives continuity on the frequency circle.
The anchored inequalities define a closed set, so the union is compact.

[Carathéodory's theorem](InputOutput/DiscreteTime/COPHull.lean) bounds
the number of points needed in a convex combination by the real dimension
of the ambient moment space plus one. A finite union of compact images of
products of simplices and point sets therefore gives the entire convex hull.

* If zero lies outside this hull, strict separation produces a linear functional
  with a uniform positive margin. [Symmetrisation](InputOutput/DiscreteTime/COPSeparation.lean)
  preserves its values on all the moments. Homogeneity gives a full COP
  multiplier and the negative frequency atoms give the strict inequality.
* If zero lies inside, [split the finite combination](InputOutput/DiscreteTime/COPIntersection.lean)
  into its two parts. A graph-only combination cannot vanish, since its
  diagonal entries are sums of squares and the columns are nonzero.
  Divide by the positive spectral mass and absorb positive factors into the
  graph columns. This gives the exact probability mixture and graph factors.
* The [CP conversion](InputOutput/DiscreteTime/RecoveryCP.lean) uses nonnegative
  increments and a separate anchored ordering for each column. The moment
  identity is tested against every real matrix. Positivity of a semidefinite
  relaxation alone does not supply these factors.

`window_iff` is a fixed-length alternative for a pointwise unit-input test.
`WindowTest.test` extends it to arbitrary complex amplitudes and hence the
almost-everywhere test used in the IQC theorem. Only this direction is needed.
The proof uses finite spectral mixtures directly. It need not approximate a
prescribed measure or restrict the frequencies to a grid.

## Recovery and the converse

[Extraction](InputOutput/DiscreteTime/RecoveryExtract.lean) selects ordered
packets with small total squared disturbance relative to output energy,
including the response after a packet ends. The Lean bound splits old
and recent samples. The [report](COP-Recovery.pdf) gives a related direct
tail estimate. The individual quantitative estimates in the report are
not all claims of the Lean theorem.

[Strict perturbation](InputOutput/DiscreteTime/RecoveryBase.lean) and
[rescaling](InputOutput/DiscreteTime/RecoveryGrow.lean) preserve the old
graph when new points are added. [Delayed copies](InputOutput/DiscreteTime/RecoveryAppend.lean)
increase output energy by more than one unit per stage while the disturbance
budget is summable. [Stabilised prefixes](InputOutput/DiscreteTime/RecoveryChain.lean)
give a single trajectory. [Interpolation](InputOutput/DiscreteTime/Recovery.lean)
takes the supremum over i of max(−1,min(wᵢ,t−xᵢ)) and multiplies by κ.
Strict properness identifies the result with the unique feedback response.
The proof uses classical choice and does not implement numerical CP search.

Applying any putative common prefix gain to this trajectory contradicts
infinite output energy. The established [physical_iff](InputOutput/DiscreteTime/IOConverse.lean)
then closes the cycle. No state-space assumptions are used.

## Reproduce

With Lean and mathlib v4.36.0, run from the repository root.

```sh
lake exe cache get
lake build InputOutput InputOutput.DiscreteTime.RecoveryExample
lake env lean -DwarningAsError=true RecoveryAudit.lean
lake env lean -DwarningAsError=true EquivalenceAudit.lean
python3 reproduction/verify_recovery.py
```

The [recovery audit](reproduction/lean-audit/RecoveryAudit.txt) and
[equivalence audit](reproduction/lean-audit/EquivalenceAudit.txt) were
generated with Lean 4.36.0 and prebuilt dependencies. All thirteen new
modules and the umbrella import were compiled with warnings treated as
errors. The audits check a unit delay at κ = 1 and list only propext,
Classical.choice and Quot.sound for the main results.
