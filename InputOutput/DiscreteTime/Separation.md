# Quadratic separation and the reduced IQC theorem

[Lean proof](Separation.lean) · [Megretski and Rantzer, Theorem 1, Step 1, pp. 821–822](https://doi.org/10.1109/9.587335)

## A dimension check

With the block convention on p. 821 the upper right block maps W to V.
The mixed term on p. 822 should therefore use
$2\operatorname{Re}(\hat\delta^*\Pi_{12}\hat w)$, equivalently
$2\operatorname{Re}(\hat w^*\Pi_{12}^*\hat\delta)$.
There is also a choice of expansion point. Expanding at $u=Gw$ gives a
remainder involving $\|u\|^2$. Expanding backwards at $v$ and taking
absolute values gives the printed bound involving $\|v\|^2$.

## Proof of quadratic_separator

For real normed spaces V and W use the maximum norm on their product.
Let B be a bounded real bilinear form, $Q(z)=B(z,z)$ and $M=\|B\|$.
Write $z=(v,w)$, $y=(u,w)$ and $r=z-y=(v-u,0)$.
Assume $Q(z)\ge0$, $Q(y)\le-\varepsilon\|w\|^2$ with $\varepsilon>0$,
and $\|u\|\le g\|w\|$ with $g\ge1$. By bilinearity,

$$
\varepsilon\|w\|^2\le Q(z)-Q(y)
=B(r,z)+B(y,r)\le M\|r\|(\|z\|+\|y\|).
$$

If $\|w\|\le\|r\|$ we already have a bound.
Otherwise $\|y\|\le g\|w\|$ and $\|z\|\le(g+1)\|w\|$.
Only in this second case do we cancel $\|w\|$, which is strictly positive.
Combining both cases gives

$$
\|w\|\le C\|r\|,\qquad
C=\max\{1,M(2g+1)/\varepsilon\}.
$$

Thus $\|v\|\le(1+gC)\|v-u\|$. This explicit constant need not be optimal.
No symmetry of B or linearity of the map from v to w enters this lemma.

## From separation to stability

In uniform_estimate, take $w=\tau\Delta(v)$ and $u=Gw$ in Mathlib's
one-sided square-summable sequence spaces. If a bounds the squared gain of G,
choose $g=\max(1,\sqrt a)$. Scalar homogeneity of G identifies the residual
with $v-\tau G\Delta(v)$. The same squared constant $k=(1+gC)^2$ works
throughout the unit interval. The IQC is only imposed on complete finite-energy
trajectories. The lemma bounded_iff_norm converts the estimate to the energy
form used by continuation.

The theorem reduced_iqc combines this with endpoint. Given finite gains for
both operators and a two-sided causal inverse at every parameter, it proves
finite gain of the inverse at one. The two-disturbance interconnection and
the DTFT construction of B are separate tasks.

To inspect the proof dependencies, import InputOutput.DiscreteTime.Separation
and use `#print axioms DiscreteIQC.reduced_iqc`.
