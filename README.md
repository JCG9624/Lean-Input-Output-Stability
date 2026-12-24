# Discrete-time input–output stability in Lean

Lean 4.36.0 and Mathlib v4.36.0. The [quadratic separator](InputOutput/DiscreteTime/Separation.md)
and continuation argument prove finite gain of the reduced feedback inverse.
The [feedback theorem](InputOutput/DiscreteTime/Feedback.lean) extends this to both disturbances. The [frequency-domain theorem](InputOutput/DiscreteTime/Frequency.md) derives the time-domain form using Parseval.

## Build and check

With Elan installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Check.lean
```

The check file contains two real-valued examples and prints axiom dependencies.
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
