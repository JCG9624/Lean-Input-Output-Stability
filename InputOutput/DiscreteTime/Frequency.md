# From a frequency-domain IQC to a bounded time-domain form

[Checked Lean source](Frequency.lean) · [Two-input conclusion](Feedback.lean)

## 1. The transform

Let X and Y be real Hilbert sample spaces and let J and K embed them
isometrically and real-linearly into complex Hilbert spaces E and F.
For real scalar samples take the usual inclusion into the complex numbers.
The frequency variable belongs to the circle of period $2\pi$ with probability
Haar measure $d\mu=d\omega/(2\pi)$.

The theorem **dtft_series** identifies the transform with the following
series converging in the norm of the frequency space.

$$
\mathcal F_J x=\sum_{n\ge0}e^{-jn\omega}Jx[n].
$$

For each index the map from a sample to its modulated function is an
isometry. Distinct indices have orthogonal ranges by Fourier orthogonality.
Mathlib's Hilbert sum construction extends these maps to a linear isometry on
square-summable sequences. Hence **parseval** gives

$$
\int \|(\mathcal F_J x)(\omega)\|^2\,d\mu=\|x\|_{\ell_2}^2.
$$

This one-sided transform need not be onto. No pointwise convergence of the
series is assumed. The notation $\hat v,\hat w$ below uses J and K respectively.

## 2. Multiplier and pullback

On the complex Hilbert direct sum $Z=E\oplus F$, **Multiplier** specifies
a field of continuous complex-linear operators satisfying all of the following.

- The field is almost everywhere strongly measurable in operator norm.
- A finite real constant $M\ge0$ bounds its operator norm almost everywhere.
- It is Hermitian almost everywhere, with one common exceptional set for all vectors.

In finite dimensions this covers measurable essentially bounded Hermitian
matrices. No realisation, factorisation or conjugate symmetry is assumed.
The norm bound gives a bounded multiplication operator on the frequency space.
For $x=(v,w)$ put $Tx=(\hat v,\hat w)$. The theorem **pullback_integral** gives

$$
B_\Pi(x,y)=\operatorname{Re}\langle Tx,M_\Pi Ty\rangle
=\int\operatorname{Re}\langle Tx(\omega),\Pi(\omega)Ty(\omega)\rangle\,d\mu.
$$

The form is real bilinear and continuous by construction. The theorem
**pullback_symmetric** uses Hermitian symmetry. The real part makes the
definition meaningful off the diagonal too. The product of sequence spaces
uses Lean's maximum norm, while the pointwise stacked vector uses the
Hilbert sum norm.

## 3. Strict separation and the closed loop

Write $H(\omega)$ for the plant frequency response. **Represents** is the
hypothesis that $\widehat{Gw}=H\hat w$ almost everywhere for each finite-energy
input. The theorem does not derive this identity from a rational transfer
function. Given one $\varepsilon>0$, assume for almost every frequency
and every complex vector b that

$$
\begin{bmatrix}H b\\ b\end{bmatrix}^{*}\Pi
\begin{bmatrix}H b\\ b\end{bmatrix}\le -\varepsilon\|b\|^2.
$$

The theorem **graph_bound** substitutes $b=\hat w(\omega)$, integrates and
uses Parseval to obtain $B_\Pi((Gw,w),(Gw,w))\le-\varepsilon\|w\|_2^2$.

Finally **classical_iqc** assumes finite gains and causality of both systems,
linearity of G, well-posedness of the reduced inverse for each $0\le t\le1$,
the representation and strict inequality above, and the same soft IQC
for all $w=t\Delta(v)$ with finite-energy v. It invokes **feedback_iqc** to
obtain a unique causal solution at $t=1$ and a uniform bound

$$
E_N(v)+E_N(w)\le K_0(E_N(f)+E_N(e))
$$

for both disturbances at every finite horizon. Only the trajectories used in
the soft IQC are required to have finite energy. The frequency inequality is
never applied to an unknown extended trajectory.
