# Discrete-time input–output stability in Lean

Lean 4.36.0 and Mathlib v4.36.0. The [quadratic separator](InputOutput/DiscreteTime/Separation.md)
and continuation argument prove finite gain of the reduced feedback inverse.
The [feedback theorem](InputOutput/DiscreteTime/Feedback.lean) extends this to both disturbances. The [frequency-domain theorem](InputOutput/DiscreteTime/Frequency.md) derives the time-domain form using Parseval.

## Proofs for proper plants and the delay convention

See the [verification guide](Verification.md) for a result-by-result index, the exact scope of the computational checks, and reproduction commands. The default build now includes the direct-term reduction, both phase propositions, periodic state startup, delay reversal and the integrated [current results audit](CurrentResults.lean).

## Scalar COP stability, duality and reconstruction

For the scalar discrete-time loop from rest, the signed plant is H = −G.
The memoryless function fixes zero and all its secant slopes lie in [0,k].
The following files connect the input–output ℓ₂ definition to the tests
and constructions below.

| Result | Proof and scope |
| --- | --- |
| Energy preservation and uniform gain | [EnergyBridge](EnergyBridge.lean) proves the equivalence for a strictly proper, absolutely summable impulse response and positive slope bound. |
| Compact frequency sets | [Theorem3](Theorem3.lean) proves the alternative at a fixed positive window length on a nonempty compact set, with at most N(2N+1)+1 graph and spectral atoms in total. |
| Periodic residual and endpoint | [GainEndpoint](GainEndpoint.lean) proves the reciprocal-gain Lipschitz bound in 1/k, failure at a positive finite stability margin and the gain lower bound. |
| Single-frequency comparison | [SCComparison](SCComparison.lean) and [SCMargins](SCMargins.lean) embed the Seiler–Carrasco candidates in the periodic scalar search and compare the three margins. |
| Zero-state experiment | [RationalStartup](RationalStartup.lean) constructs one finite-energy disturbance that reproduces a periodic witness. The finite pulse in the recurrence is filtered through the denominator inverse before entering the external port. |
| Finite certification | [FiniteCertificate](FiniteCertificate.lean) and [CertificateSearch](CertificateSearch.lean) relate the strict periodic gap to an exact rational search over recurrence windows. [DelayDemo](DelayDemo.lean) includes executable examples. |

The search assumes the model identities and a summable denominator inverse.
It eventually accepts every stable instance in that domain. A timeout is
inconclusive. The returned index is a window length parameter, with no
claim that it equals a period.

From the repository root with the pinned Lean toolchain installed, run

```sh
lake exe cache get
lake build CompactCOP SingleFrequency EnergyBridge GainEndpoint
lake build RationalStartup FiniteCertificate PaperAudit
for file in PaperAudit AuditTheorem3 AuditSC EnergyBridge GainEndpoint AuditStartup AuditFinite
do
  lake env lean -DwarningAsError=true "$file.lean" || exit 1
done
```

The audit files print theorem statements or axiom dependencies. The existing
declaration `Grid.theorem6_full` is the matching-grid theorem. The
`Gap.proposition8_*` declarations give the periodic residual results.

## Fixed dimension and uniform gain across finite lifts

For a strictly proper scalar plant with absolutely summable impulse response,
consider its action on each of d channels. The feedback map fixes zero.
For k > 0, [LiftGradient](LiftGradient.lean) proves that cyclic monotonicity
of the transformed pairs (s − y/k, y) is equivalent to the map being the
gradient of a convex function with k-Lipschitz gradient.

* **Fixed d.** `LiftCOP.fixed_gradient_iff` characterises a common ℓ₂ gain
  over these maps by a finite-window frequency inequality. [LiftRank](LiftRank.lean)
  tests multiplier validity on positive semidefinite Gram matrices of rank at
  most d satisfying the anchored permutation inequalities. For d = 1,
  [LiftCOP.scalar_iff](LiftEndpoints.lean) recovers the full copositive test.
* **All finite lifts.** `LiftCOP.lifted_gradient_iff` requires one gain bound
  across all finite dimensions. For a window of length N, every Gram matrix
  has rank at most 2N. [LiftOZF](LiftOZF.lean) uses separation to obtain
  an equivalent FIR OZF test. If the test fails, `LiftCOP.finite_witness`
  gives a finite violation of any proposed gain bound in normalised coordinates.
  The dimension and map may depend on that bound.

After fetching the Mathlib cache, run the following from the repository root.

```sh
lake build LiftConverse
lake env lean -DwarningAsError=true LiftAudit.lean
lake env lean -DwarningAsError=true LiftGradientAudit.lean
```

The two audits print definitions, theorem statements and 29 axiom reports.
The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

### From anchored permutations to FIR OZF multipliers

[LiftCycle](LiftCycle.lean) constructs a cycle for each signed lag.
[LiftApprox](LiftApprox.lean) proves that for every usual FIR OZF symbol
m and every positive δ, an anchored mixture represents m + δ exactly.
The window may grow as δ decreases. Uniform approximation preserves
a strict frequency margin.

[LiftPropositionB1](LiftPropositionB1.lean) contains three results in
the `LiftCOP.FIR` namespace.

* `strict_iff` proves equivalence of strict certificate existence for
  anchored mixtures and normalised FIR OZF multipliers with nonzero signed lags.
* `all_lifts` relates the normalised test to one common gain across all finite lifts.
* `physical_witness` gives a violation at horizon N in dimension 2N if
  the test fails and the impulse-response tail bound holds for the proposed gain.

To check these proofs after fetching the Mathlib cache, run

```sh
lake build FIRConverse
lake env lean -DwarningAsError=true LiftFIRAudit.lean
```

[LiftFIRAudit](LiftFIRAudit.lean) prints the definitions and 28 axiom reports.
The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## State-space COP equivalence

[Theorem2LMI.lean](Theorem2LMI.lean) proves `DiscreteIQC.Converse.LMI.theorem2_state_space`.
For a strictly proper scalar plant with a finite-dimensional Schur realisation,
uniform finite gain over the static slope-restricted class fixing zero is
equivalent to feasibility of the strict state-space inequality for **some**
finite window in the exact copositive cone. The equivalence holds both with
positive semidefinite storage and with positive definite storage of unit trace.
Both versions impose trace one. The proof gives no fixed window size or
necessity guarantee for a relaxation of the cone.

- [StrictStorage](StrictStorage.lean) and [MatrixLMI](MatrixLMI.lean) construct a positive definite storage and normalise the certificate.
- [UniformSupply](UniformSupply.lean), [Disturbance](Disturbance.lean) and [LMISufficiency](LMISufficiency.lean) handle the disturbance and derive the finite-prefix gain using semidefinite storage.
- [WeightedGain](WeightedGain.lean) proves a separate estimate with linearly increasing sample weights.

After installing the dependencies below, check this result and print its axiom dependencies with

```sh
lake build AndreyPD
lake env lean -DwarningAsError=true AndreyPD.lean
```

[AndreyPD.lean](AndreyPD.lean) audits the main declarations. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Discrete-time KYP and the direct Theorem 2 bridge

[DiscreteKYP.lean](DiscreteKYP.lean) proves the strict discrete-time KYP lemma by separation and the non-strict version by compactness. Both resolvent statements assume no unit-circle eigenvalue. The non-strict theorem also assumes controllability. Neither conclusion constrains the sign of the storage.

For a Schur realisation of the signed strictly proper plant, [Markov.lean](Markov.lean) and [Theorem2Bridge.lean](Theorem2Bridge.lean) identify the zero-state finite sections and the uniform gain in the two formulations. The impulse response is h[0] = 0 and h[j+1] = CAʲB. The proof derives absolute summability.

[AndreyKYP.lean](AndreyKYP.lean) gives a direct frequency-to-matrix proof in `DiscreteIQC.Converse.KYPLink`.

- [KYPResponse](KYPResponse.lean) evaluates the Markov series on a phasor pair. [KYPWindow](KYPWindow.lean) proves regularity of the augmented system and the exact delay powers.
- [KYPFrequency](KYPFrequency.lean) relates the almost-everywhere bound with a uniform margin to pointwise strict negativity. With b = 1/κ, the LMI stacks [Cx − bu, u] and the normalised frequency test stacks [bu, Cx − bu]. The change of coordinates T(r,u) = (bu,r) preserves the anchored COP constraint in both directions.
- `fixed_kyp` preserves the window N = n+1 and transforms M to TᵀMT. The LMI has a strict pencil and **unrestricted symmetric storage**. `window_iff` quantifies over the exact COP cone at this same length.
- `theorem2_kyp` links existence of such a signed certificate to uniform gain and to the trace-one semidefinite and positive-definite storage tests. The gain and positive-storage arguments allow a different window and multiplier. KYP alone gives no fixed-window positive-storage conclusion.

After installing dependencies, run

```sh
lake build AndreyKYP
lake env lean -DwarningAsError=true AndreyKYPAudit.lean
```

[AndreyKYPAudit.lean](AndreyKYPAudit.lean) prints the axiom dependencies for the main theorems. Each should list only `propext`, `Classical.choice` and `Quot.sound`.

## Periodic realisations and the dual window hierarchy

| Result | Lean declarations | Audit |
| --- | --- | --- |
| Scalar reconstruction | [Translation interval, midpoint and interpolation](Theorem6Explicit.lean), including `Multi.Explicit.construct` and `destabilising` | [Audit](Audit.lean) |
| Proposition 7 | [Dim.prescribed, Dim.minimum_on_grid and Dim.grid_endpoints](Proposition7.lean) relate the minimum feasible rank to the minimum signal dimension on a fixed grid. | [Audit7](Audit7.lean) |
| Two-channel example | At slope 21/10, [no scalar period is possible](NoScalarPeriod.lean). A [two-channel witness](FiveWitness.lean) has period five. [Dim.Five.minimum_dimension](PeriodFive.lean) proves minimality. | [AuditFive](AuditFive.lean) |
| Proposition 8 | [CPDual.spectral_data and onSet_antitone](DualHierarchy.lean) preserve spectral data under [projection to shorter windows](DualProjection.lean). | [AuditHierarchy](AuditHierarchy.lean) |
| Theorem 9 | [finite_convergence and slopes_exact](DualHierarchy.lean) give exactness for window length at least the grid size. [hierarchy_construct](HierarchyConstruction.lean) recovers a scalar function. | [AuditHierarchy](AuditHierarchy.lean) |

For the two-channel example, [the circular recurrence](FiveWitness.lean) is checked entry by entry.
The scalar exclusion [uses the same recurrence](FiveScalar.lean) and the existing [scalar margin proof](StabilityProofs/ExactMargin.lean).
The signal class in the rank theorem is specified by `Dim.Allowed` and `Dim.Realises`. The two-channel result concerns a single vector map in this class.

After fetching the mathlib cache, run the following from the repository root.

```sh
lake build Theorem6Explicit Proposition7 PeriodFive DualHierarchy
for f in Audit Audit7 AuditFive AuditHierarchy
do
  lake env lean -DwarningAsError=true "$f.lean" || exit 1
done
```

## StabilityProofs results

[StabilityProofs.lean](StabilityProofs.lean) imports the new proofs. For a real, strictly proper scalar plant with absolutely summable impulse response, the stability question is whether one finite gain bound holds for all static nonlinearities fixing zero with secant slopes in $[0,k]$.

- **Peak criterion.** The [peak audit](StabilityProofs/PeakAudit.lean) checks the equivalence between uniform stability and a finite-window peak exclusion, including a recurrence formulation for rational plants. For Kharitenko’s Example 2, [Andrey.exact_margin](StabilityProofs/ExactMargin.lean) proves stability exactly for $0 \le k < 73/34$. The endpoint fails. [Peak.G1.classification](StabilityProofs/Peak/Example.lean) shows that nine samples are necessary and sufficient for the recurrence peak test at positive subcritical slopes.
- **Periodic duality.** With both the window and frequency grid of size $p$, [theorem6_full](StabilityProofs/Theorem6.lean) equates a completely positive dual certificate supported on that grid with a nonzero $p$-periodic solution for one admissible scalar function. The period need not be minimal. Such a solution gives an upper bound on the absolute-stability margin.
- **Worst-case gain.** [proposition8_bounds and proposition8_limit](StabilityProofs/Proposition8.lean) show that the minimum periodic residual bounds the reciprocal worst-case gain from above. Subtracting an explicit boundary term gives a lower bound. The term vanishes as the period grows, so the residual converges to the reciprocal gain, with limit zero for infinite gain.
- **Multiharmonic examples.** [Multi.M5_bracket and Multi.M10_sharp](StabilityProofs/Summary.lean) concern periods up to five and ten respectively. The M5 threshold lies in $(0.4604188,0.4604189]$. For M10, [Multi.Tighter37.counterexample](StabilityProofs/Tighter37.lean) constructs a period-37 solution at $k=0.4449305477$, below the threshold for periods up to ten. This gives an upper bound. Global optimality remains open.

[Verify the proofs](#build-and-check) or start with the [multiharmonic audit](StabilityProofs/MultiAudit.lean).

## Full COP equivalence and one destabilising nonlinearity

[The Lean theorem](InputOutput/DiscreteTime/COPEquivalence.lean) connects failure
of every strict full COP multiplier to the existence of **one** bounded continuous
slope-restricted function and **one** finite-energy disturbance whose unique output
has infinite energy and tends to zero. It covers real strictly proper scalar
convolutions with absolutely summable impulse response and any positive slope bound.

The [proof guide](COP-Equivalence.md) explains the separation argument, the
quantifiers on the window length, and how to reproduce the Lean audits.

## COP proofs and periodic duality

| Result | Verification |
| --- | --- |
| From CP certificates to one destabilising nonlinearity | [Separation](InputOutput/DiscreteTime/COPSeparation.lean), [recovery](InputOutput/DiscreteTime/RecoveryCP.lean) and [equivalence audit](EquivalenceAudit.lean) |
| COP converse and exact arithmetic checks | [Reproduction guide](reproduction/README.txt) |
| COP duality and the minimum window length for Kharitenko’s Example 2 at slope 2 | [Three-sample obstruction](reproduction/verify_three.py) and [four-sample certificate](reproduction/verify_four.py) |
| Periodic duality, finite-period tests and worst-case gain | [Lean proof](InputOutput/DiscreteTime/Periodic.lean) and [axiom audit](PeriodicAudit.lean) |

For a strictly proper real scalar plant with an absolutely summable impulse response,
`physical_duality` characterises the absence of a common finite gain by approximate
periodic orbits at every sufficiently large period. The theorem allows a different
admissible nonlinearity at each period. The theorem `single_period_iff` gives a
stability test at one period when the minimum residual clears an explicit tail bound.

The [residual audit](StabilityProofs/ResidualAudit.lean) now checks the quantitative gain estimate in Lean. The numerical examples are documented separately. To reproduce the
exact arithmetic checks, run the verification scripts under `reproduction/`.
They need only the Python 3 standard library.

```sh
python3 reproduction/verify_three.py
python3 reproduction/verify_four.py
```

## Finite-window copositive converse

Start with the [input–output theorem](InputOutput/DiscreteTime/IOConverse.lean). For strictly proper real
convolution with an absolutely summable impulse response, the theorem equates
uniform finite-energy stability over a scalar slope-restricted class with
a finite-window full copositive multiplier and strict frequency separation.

| Result | Lean |
| --- | --- |
| Direct input–output equivalence | [IOConverse](InputOutput/DiscreteTime/IOConverse.lean) |
| Schur realisations | [Schur](InputOutput/DiscreteTime/Schur.lean) |
| Quadratic storage construction | [Converse](InputOutput/DiscreteTime/Converse.lean) |

The input–output proof uses normalised output first. The state-space proofs
use residual first. The results concern full copositive multipliers.

## Build and check

Install Git and [Elan](https://github.com/leanprover/elan). For a fresh checkout, run

```sh
git clone https://github.com/JCG9624/Lean-Input-Output-Stability.git
cd Lean-Input-Output-Stability
lake env lean --version
lake exe cache get
lake build
```

The pinned toolchain is Lean 4.36.0. The cache command downloads precompiled Mathlib dependencies. The default build includes the input–output, state-space, periodic realisation and window hierarchy proofs. To build the new library and its dependencies alone, use `lake build StabilityProofs`.

### Inspect the new proofs

After building, run this loop from the repository root in a POSIX shell. It stops on the first failed check and treats warnings as errors.

```sh
(
  set -e
  for audit in PeakAudit MarginAudit GridAudit ResidualAudit MultiAudit Tighter37
  do
    lake env lean -DwarningAsError=true "StabilityProofs/$audit.lean"
  done
)
```

For a single result, run `lake env lean -DwarningAsError=true StabilityProofs/GridAudit.lean` and look for `DiscreteIQC.IO.Grid.theorem6_full`. The `#print axioms` lines list the assumptions used by each named declaration. Expect only subsets of `propext`, `Classical.choice` and `Quot.sound`. An entry for `sorryAx` would signal an admitted proof. These audits inspect selected declarations.

### Check the original library

```sh
lake env lean -DwarningAsError=true Check.lean
lake env lean -DwarningAsError=true IQCAudit.lean
lake env lean -DwarningAsError=true OZFAudit.lean
lake env lean -DwarningAsError=true IOAudit.lean
lake env lean -DwarningAsError=true PeriodicAudit.lean
```

Check.lean tests the library and prints axiom dependencies. IQCAudit.lean checks a stable loop and a well-posed unstable loop, both with a unit delay.
The expected axioms are propext, Classical.choice and Quot.sound.

## Conventions

A signal is a function from the natural numbers to a sample space.
The truncation $P_N$ keeps samples $0,\ldots,N-1$. Write

$$E_N(x)=\sum_{n=0}^{N-1}\|x[n]\|^2.$$

`GainSq F k` means $k\ge 0$ and $E_N(Fx)\le k E_N(x)$ for every signal
and every horizon. Thus a norm gain of 3 corresponds to a squared gain of 9.
For MIMO signals use Euclidean sample spaces when Euclidean energy is intended.

## Reading the proofs

All declarations are in the namespace `DiscreteIQC`.

1. [Energy](InputOutput/DiscreteTime/Energy.lean) connects bounded prefix
   energies to square summability and proves composition of gains and causality.
2. [Continuation](InputOutput/DiscreteTime/Continuation.lean) proves the
   abstract truncation and induction lemmas. In `lift_estimate`, truncate the
   residual and solve again. Causality of the inverse preserves the prefix.
3. [Homotopy](InputOutput/DiscreteTime/Homotopy.lean) proves `endpoint`.
   Let $H=G\circ\Delta$ and $A_t x=x-tH(x)$. Assume $H$ has squared gain
   $d$ and each $A_t$ has a two-sided causal inverse for $0\le t\le1$.
   Assume a uniform $k\ge0$ such that for every finite-energy $x$ and every
   real $b$,

$$
(\forall N,\ E_N(A_t x)\le b)\quad\Longrightarrow\quad
(\forall N,\ E_N(x)\le k b).
$$

Then the inverse of $A_1$ has squared gain $k$. The proof chooses a positive
integer $M$ with $4kd/M^2\le1$. If $s=t+1/M$, the triangle inequality gives

$$E_N(A_t x)\le 2E_N(A_s x)+2E_N(Hx)/M^2.$$

A bound of $k$ at $t$ gives a provisional bound of $4k$ at $s$.
This ensures that the inverse at $s$ preserves finite energy. Applying
`lift_estimate` again restores $k$ before the next step. No finite-horizon
IQC or incremental gain of the nonlinearity is assumed.

4. [Separation](InputOutput/DiscreteTime/Separation.lean) proves the uniform
   estimate from a bounded bilinear form and the two graph inequalities.
   The theorem `reduced_iqc` applies `endpoint` to obtain finite gain.

## Why we may set the second disturbance to zero

For $v=Gw+f$ and $w=\tau\Delta(v)+e$, the lemma `eliminate_e` proves

$$
v-\tau G\Delta(v)=f+Ge,\qquad w=\tau\Delta(v)+e.
$$

Linearity of G gives this equivalence on unrestricted sequences.
The reduced problem uses the input $f+Ge$. The original second output
is recovered by adding $e$ to the reduced second output.

At $\tau=1$, let $a,d,k$ bound the squared gains of $G,\Delta$ and the
reduced inverse. With $F=E_N(f)$ and $E=E_N(e)$, the construction
`restore_e` gives the unique causal solution at every horizon and proves

$$
E_N(v)\le 2k(F+aE),\qquad E_N(w)\le 2d E_N(v)+2E.
$$

Thus $E_N(v)+E_N(w)\le K(F+E)$ with $K=2(1+2d)k(1+a)+2$.
This conservative choice avoids any division by a gain. The theorem
`feedback_iqc` obtains existence of such a bound directly from the
abstract soft IQC, strict graph inequality, finite gains, causality and
well-posedness of the reduced loop along the homotopy.

## Frequency-domain result

[Frequency.lean](InputOutput/DiscreteTime/Frequency.lean) proves the one-sided DTFT isometry and the classical stacked IQC theorem assuming the plant frequency representation.
The mathematical reference is A. Megretski and A. Rantzer,
[System Analysis via Integral Quadratic Constraints](https://doi.org/10.1109/9.587335),
IEEE Transactions on Automatic Control 42 (1997), Theorem 1, Steps 1 and 2.

## Unit delay and the sign of the DTFT

[Delay.lean](InputOutput/DiscreteTime/Delay.lean) supplies a plant for which
the frequency representation is derived from the time-domain operator.
The operator S inserts zero at index 0 and sets $(Sx)[n+1]=x[n]$.
The identity $E_{N+1}(Sx)=E_N(x)$ gives squared gain one and exact norm
preservation on square-summable inputs.

For each Fourier mode, multiplication by the character of index $-1$
moves the mode of index $-n$ to index $-(n+1)$. The bounded linear map
**phaseMap** implements this multiplication on frequency functions.
It commutes with the convergent series in **dtft_series**, giving

$$
\widehat{Sx}(\omega)=e^{-j\omega}\hat{x}(\omega)
\quad\text{almost everywhere}.
$$

**phase_exp** identifies the character on real representatives.
**phase_quarter** checks that the response at $\omega=\pi/2$ is $-j$.
This point evaluation concerns the continuous response, not an arbitrary
representative of an $L_2$ spectrum. **delay_represents** proves the
plant representation used by **classical_iqc** for any admissible
sample embedding. Check.lean also instantiates it for real scalar inputs.

## Arbitrary delays and rectangular FIR plants

[FIR.lean](InputOutput/DiscreteTime/FIR.lean) treats a finite set of tap
indices $s$ and real matrices $A_r$ with $l$ rows and $m$ columns. In Lean,
use `Finset.range (N+1)` for the indices 0 through N. Sparse sets work too.
With zero extension to negative indices,

$$
(Gx)[n] = \sum_{r\in s,\ r\le n} A_r x[n-r],\qquad
H(e^{j\omega})=\sum_{r\in s}e^{-jr\omega}A_r.
$$

1. **shift_apply** and **shift_norm** prove the zero padding convention and
   the isometry of any nonnegative delay. **dtft_shift** iterates the unit
   delay law in the frequency space.
2. **fir_gain** applies the triangle inequality to the truncated outputs in
   the sequence space. At every horizon N the induced norm is bounded by the
   sum of the coefficient operator norms. The parameter of GainSq is the
   square of this sum. Cancellation may make the true gain smaller.
3. **dtft_tap** moves the complexified coefficient through the convergent
   Fourier series. **fir_represents** sums the identities on a common
   full-measure set. **tap_compat** proves the real and complex matrix
   actions agree on embedded real vectors.
4. **matrixFIR_iqc** uses these facts to discharge the plant assumptions
   of **classical_iqc**. The user supplies the nonlinear operator's gain
   and causality, the multiplier and soft IQC, the uniform strict frequency
   inequality and well-posedness throughout the homotopy.

The tests in Check.lean use arbitrary two-by-three coefficients at delays
0 and 2. At index 1 only the direct term contributes. At index 3 both
terms contribute. A nonzero direct term can produce an algebraic loop,
so well-posedness remains an explicit hypothesis.

## Finite-gain LTI plants

[LTI.lean](InputOutput/DiscreteTime/LTI.lean) provides two ways to apply
the frequency-domain IQC theorem to real rectangular MIMO plants.

**lti_iqc** starts with a real linear map on one-sided sequences, a
finite-horizon energy estimate and commutation with the unit delay.
For a linear map the estimate implies causality by applying it to
$x-P_Nx$ (**linear_gain_causal**). Conversely, a causal map with a
global squared norm bound on $\ell_2$ satisfies the finite-horizon
estimate by applying the bound to $P_Nx$ (**gain_of_global_bound**).

The columns of **response** are the $L^2$ Fourier transforms of the
outputs to unit impulses in each input channel. The identity

$$\widehat{Gx}(\omega)=H(\omega)\widehat x(\omega)$$

holds almost everywhere for each square-summable input. First prove
it for impulses at time zero, then use delay commutation and linearity
to cover finite inputs. For general inputs, the truncations and their
outputs converge in $\ell_2$. The DTFT is an isometry, so both spectra
converge in $L^2$. A common subsequence converges almost everywhere,
where the finite-dimensional matrix action is continuous. This proves
**lti_represents** without an absolute summability assumption. The
argument uses representatives of the columns up to null sets.

**convolution_iqc** starts with real matrix coefficients satisfying
$\sum_{k=0}^\infty\|A_k\|_{2\to2}<\infty$. The gain bound follows by
truncating the impulse response at each finite horizon. In this case
**seriesResponse_hasSum** proves, for every frequency and vector $b$,

$$H(e^{j\omega})b=\sum_{k=0}^\infty e^{-jk\omega} A_k b.$$

**convolution_represents** identifies this response almost everywhere
with the impulse construction. Both IQC theorems retain the same
multiplier, uncertainty, scaled soft IQC, uniform strict FDI and
well-posedness requirements as **classical_iqc**. The uncertainty
may be nonlinear and time varying.

## Sharp induced gain and the boundary $H^\infty$ norm

[HInfinity.lean](InputOutput/DiscreteTime/HInfinity.lean) proves that a
finite-gain real LTI plant on one-sided sequences satisfies

$$\|G\|_{\ell_2\to\ell_2}
=\operatorname*{ess\,sup}_{\omega}\|H(\omega)\|_{2\to2}.$$

Here $H$ is any complex matrix response representing $G$ under the DTFT.
The pointwise norm is the Euclidean operator norm (largest singular value).
The essential supremum uses normalised Haar measure on the circle. The
result concerns boundary values, without assuming absolute summability
or requiring an analytic extension in the formal statement.

For each $\gamma\ge0$, **gainSq_iff_hInfNorm_le** gives the equivalent test

$$\bigl(\forall x,N,\ \|P_NGx\|_2^2\le\gamma^2\|P_Nx\|_2^2\bigr)
\quad\Longleftrightarrow\quad \|H\|_\infty\le\gamma.$$

The parameter in **GainSq** is squared. The original finite gain witness
can be conservative. **onEnergy** is the restriction to $\ell_2$ and
its operator norm gives the optimal gain.

### Why real inputs suffice

Fix a complex direction $z=u+jv$ and a frequency $\omega$. Drive two
copies of the plant with the real and imaginary parts of $e^{jn\omega}z$.
Only the first $N$ samples enter a horizon-$N$ estimate. The two input
energies add to $N\|z\|^2$. Linearity and delay commutation give the
demodulated output at sample $n$ as the partial Fourier sum $S_n(\omega)z$
of the impulse response. Consequently,

$$\left\|\frac{1}{N}\sum_{n=0}^{N-1}S_n(\omega)z\right\|^2
\le\frac{1}{N}\sum_{n=0}^{N-1}\|S_n(\omega)z\|^2
\le\|G\|^2\|z\|^2,\qquad N>0.$$

The first inequality is Cauchy–Schwarz. The partial sums converge in
$L^2$, hence their Cesàro means also converge in $L^2$. A subsequence
converges almost everywhere. Taking a countable dense set of directions
and using continuity gives **response_bound** on a common full-measure
set. Parseval gives the reverse inequality. **represents_unique** shows
that changing the representing response only changes a null set.

Use **lti_hInfNorm** for the canonical impulse response, **hInfNorm_eq**
for any verified representation, or **convolution_hInfNorm** for the
absolutely summable series. Check.lean tests the unit delay and a
two-output, three-input convolution.

## O'Shea–Zames–Falb and copositive multipliers

The namespace **DiscreteIQC.OZF** implements the finite-window results of
Lectures 6–8 of the copositivity study notes and their application to the
two-disturbance feedback theorem. All dimensions below count actual samples.
The origin is an extra label only for sorting.

### Exact finite data and certificates

[OZF.lean](InputOutput/DiscreteTime/OZF.lean) treats one real scalar map
$\phi(0)=0$ with all secant slopes in $[0,1]$. **Slope** requires both
$\phi$ and $I-\phi$ to be nondecreasing. Write $x=\phi(s)$ and $y=s-x$.
**K** requires $(x_i-x_j)(y_i-y_j)\ge0$ for every pair including the
origin. **valid_iff_graph** proves exactness by constructing the interpolant

$$\phi(r)=\max_i\min(x_i,r-y_i).$$

Sort $x+y$ including the anchor. Ties cause no ambiguity since both
coordinates then coincide. The matrix $L_\sigma$ maps nonnegative adjacent
gaps back to the original signed time labels, subtracting the cumulative
gap at the origin. Put $K_\sigma=\operatorname{diag}(L_\sigma,L_\sigma)$.

* **full_iff** proves that $z^\top Pz\ge0$ for all admissible
  $z=[x;y]$ iff $K_\sigma^\top P K_\sigma$ is copositive for every order.
  The implementation tests quadratic values, so it also accepts the
  symmetric part implicitly if the matrix supplied is nonsymmetric.
* **ozf_iff** proves the corresponding cross-term characterisation
  for $y^\top Mx$. All off-diagonal entries must be nonpositive and all
  row and column sums must be nonnegative. Symmetry of $M$ is unnecessary.
* **ozf_cop_iff** connects the two using the symmetric block with lower-left
  $M/2$, upper-right $M^\top/2$ and zero diagonal blocks.

### A strict separation at two samples

[COPExample.lean](InputOutput/DiscreteTime/COPExample.lean) checks the
Lecture 8 example attributed there to Kharitenko. Take
$P=[I,B^\top;B,I]$ with $B=[3/4,1;-2,3/4]$. **Example.certificate**
proves validity. **Example.beyond** excludes a PSD remainder after
subtracting any valid OZF cross term. In our normalisation the test
$x=(1,0),y=(0,1)$ forces $M_{21}\le-2$. The row sum then gives
$M_{22}\ge2$. At $x=(0,1),y=(-1,1/4)$ the full form is $7/16$ while
the cross term is at least $1/2$. These are tests of global PSD.
This separation concerns finite forms. It does not by itself separate
classes of plants certified stable.

### From overlapping windows to feedback stability

[WindowIQC.lean](InputOutput/DiscreteTime/WindowIQC.lean) uses arbitrary
delays $d_i\ge0$ and zero prehistory. **hard_prefix** proves every
finite sum on unrestricted inputs. **window_sum** proves convergence
of the full sum on square-summable pairs. **soft** proves the scaled
IQC for every $0\le t\le1$, using $x=t\phi(v)$ and $y=v-x$.

For $v=Gw+f$ and $w=\phi(v)+e$, let $p_i=e^{-j\omega d_i}$.
The plant test in **cop_frequency** uses $z=[p b;p(G-1)b]$ and
$\operatorname{Re}(z^*Pz)\le-\varepsilon |b|^2$ for every complex $b$
almost everywhere. **ozf_scalar** reduces this to

$$\operatorname{Re}\big(\overline{1-G(e^{j\omega})}\,p^*Mp\big)
\ge\varepsilon>0.$$

Both theorems require a causal linear finite-gain plant with a verified
frequency representation and well-posedness along the homotopy. Both
conclude a uniform finite-horizon gain bound with both disturbances.
The scalar frequency inequality uses the positive feedback convention.

[OZFAudit.lean](OZFAudit.lean) checks the signed three-sample value 41
and proves stability for clipping to $[-1,1]$, $G=z^{-1}/4$, and
$p^*Mp=2-e^{-j\omega}$ with margin $1/4$. The proof constructs the
causal inverse recursively for every homotopy parameter.

The scope is finite windows of arbitrary size. There is no numerical
copositivity solver or claim of a converse for robust stability here.

## Lecture 14. Finite-window full COP converse

[Converse.lean](InputOutput/DiscreteTime/Converse.lean) works in
`DiscreteIQC.Converse`. The real scalar loop starts from rest, with
p⁺ = A p + B y, s = C p + w, y = φ(s), x = s − b y, b = 1/κ > 0.
The same φ fixes zero and has slopes in [0,κ]. Both bφ and id − bφ
are monotone. Windows contain x first, then y, oldest first within each group.

* `Robust` asks for one positive squared gain g with Σ y² ≤ g Σ w²
  on every finite prefix for every allowed φ. Quantifying over s covers
  the trajectories by taking w = s − Cp. Strict properness makes the
  forward recursion explicit.
* `prefix_iff` identifies this bound at N = n+1 with full COP validity
  of P = g [I,−F]ᵀ[I,−F] − [0,I]ᵀ[0,I], where F is the truncated
  zero-state map from y to Cp − b y. Interpolation uses one φ for the window.
* `free_plant` proves necessity in (14.1) for every state and free input.
  `robust_iff` proves equivalence using the stronger storage inequality
  with external term H w². The reverse implication `sufficient` gives
  squared gain H/ε by summing along actual trajectories.
* `one_window_iff` gives a sufficient window length N ≥ 2(2gd+1)L
  for the particular block above. A certificate at one such length gives
  a uniform gain, which may exceed g.
* `Stable` assumes positive d,L satisfying
  d‖Ap + Bu + r‖² + ‖p‖² + (Cp)² ≤ d‖p‖² + L(u² + ‖r‖²)
  for arbitrary p,u,r. The theorem `contractive_iff` derives the result
  from ‖Ap‖² ≤ ρ‖p‖² with ρ < 1 in the chosen inner product.

The storage minimises a quadratic cost over past plant states with a fixed
endpoint and fixed sample history. Penalising transition and output errors
allows inconsistent histories, including augmented states unreachable
from rest. The penalty on transition and output errors increases with
the sample index. The penalty on y decreases. Shifting the window then
produces a strict margin. The finite-dimensional minimisation is proved
by solving the stationarity equations in `eliminate`.

`Example` checks a nonzero plant with transfer function z⁻¹/2 and κ = 1.
The full COP result leaves open the separate question of restricting
the certificate to OZF multipliers or replacing COP by PSD plus entrywise
nonnegativity in this development.

## Schur stability in the original coordinates

[Schur.lean](InputOutput/DiscreteTime/Schur.lean) proves
`DiscreteIQC.Converse.schur_iff`. For a finite-dimensional real plant,
`Schur G` implies `Robust G ↔ Feasible G`. Only A enters the Schur test.
We test the spectrum over ℂ of f ↦ f ∘ A on complex-valued real-linear
covectors. Its matrix in dual coordinates is the transpose of A.
This avoids overlooking nonreal eigenvalues of a real matrix.

Gelfand's formula gives a positive integer m with ‖A^m‖ < 1.
The proof embeds the state into the range of x ↦ (x,Ax,…,A^(m−1)x).
The squared norm there telescopes under A. The original plant predictions
are unchanged and the augmented state norm can only increase.
The quadratic storage pulls back to the original coordinates with
the same strict margin. The converse implication uses the original
sufficiency theorem. The single-window bound uses the
open-loop constants for the embedded plant.

## Direct input–output equivalence

[IOConverse.lean](InputOutput/DiscreteTime/IOConverse.lean) proves
`DiscreteIQC.IO.physical_iff` for h[0] = 0, h absolutely summable, κ > 0.
No state-space realisation is required. The scaled plant has impulse response
κh and the window order is [y/κ, s−y/κ], oldest samples first in each block.
The theorem derives the causal inverse by forward recursion. It also derives
the plant gain and Fourier representation from absolute summability.
The same squared gain works across the whole nonlinearity class.


Run `lake env lean -DwarningAsError=true IOAudit.lean` for positive and negative
tests of the equivalence, in addition to the checks above.
