# A failed Fourier entropy estimate and a stronger periodic Fisher bound

This note addresses the equations in Lu, Górecki, Macchiavello and Maccone, [*Number of bits returned by a quantum estimation*, arXiv:2403.17345v2](https://arxiv.org/pdf/2403.17345), associated with [Physical Review A 110, 032405 (2024)](https://doi.org/10.1103/PhysRevA.110.032405). Equation numbers below refer to the arXiv manuscript. All logarithms are natural.

**Finding.** The authors describe Eq. (20) as a numerical suggestion. It fails, including for feasible Fourier data. Their periodic mutual-information inequality (16) is nevertheless valid under the usual finite-Fisher regularity assumptions. A proof below bypasses (20), gives a strictly smaller upper bound at every positive budget, and gives the exact leading constants of the optimized measurement problem at both ends.

## A counterexample to (20)

Take an integer distribution with masses $q/2,1-q,q/2$ on $-1,0,1$, where $q=e^{-20}$. The second moment and variance are both $q$. Its entropy exceeds $20q$, whereas
$$
\tfrac12\log(1+2\pi e q)\le\pi e q<16q.
$$
The discrete Gaussian maximizing entropy at this moment must do at least as well as this trial distribution. The violation also fits the Fourier representation (17). Use one deterministic outcome on the $2\pi$ circle and prior density
$$
p(\theta)=\big(\sqrt{1-q}+\sqrt{2q}\cos\theta\big)^2/(2\pi).
$$
The bracket is positive, so the squared Fourier coefficients of the root amplitude with the paper's normalization are exactly the displayed masses. A deterministic outcome conveys zero bits. This example contradicts the intermediate estimate alone. [Fourier.lean](Fourier.lean) proves positivity of the weights and the comparison of the two entropies including the numerical constants, normalization and second moment. The Fourier substitution is elementary and not part of the Lean file.

## A replacement for (16)

For a phase of period $L$ with density $p$ and observation $Y$, define
$$
z=\frac{L^2}{4\pi^2}\left(J(p)+\int p(x)J(Y\mid x)\,dx\right),
\qquad J(f)=4\int|(\sqrt f)'|^2 .
$$
Use the square-root Sobolev convention for Fisher information, with periodic boundary conditions. Assume finite $z$ and regular likelihoods for the score identity, or equivalently use as $z$ the rescaled **mean posterior** Fisher information. For a quantum measurement its likelihood Fisher information can be replaced by the quantum Fisher information. Let
$$
B(z)=
\begin{cases}
6\log(1+z/12),&0\le z\le12/11,\\
\tfrac12\log((12/11)^{11}z),&z\ge12/11 .
\end{cases}
$$
Then
$$
\boxed{I(X;Y)\le h(p)-\log L+B(z).}
$$
Here $h$ is differential entropy. The function is concave and continuously differentiable at the junction. It is strictly smaller for positive $z$ than $\frac12\log(1+(\pi e/2)z)$ used in (16). Indeed $B(z)\le\frac12\log(1+ez)$ by the cruder dissipation estimate proved below, and $\pi>2$.

### Proof by heat flow

For a density $f$ on the standard $2\pi$ circle, let $D(f)=\log(2\pi)-h(f)$. Run the heat equation $\partial_t f=f''$ on the circle, and put $J=J(f)$. For smooth positive inputs, differentiating and integrating by parts gives
$$
D'=-J,\qquad -J'/2=\int f\big((\log f)''\big)^2=:K.
$$
For example writing $u=\log f$ gives $\partial_t u=u''+(u')^2$, and integration of $(f(u')^3)'$ cancels the cubic and quartic terms in $J'$. Cauchy–Schwarz yields $K\ge J^2$ since $\int f(\log f)''=-J$.

Also put $w=\sqrt f$. Integrating $(w'^3/w)'$ over the circle gives
$$
K=4\int (w'')^2+\tfrac43\int (w')^4/w^2
\ge J+J^2/12 .
$$
Use the periodic Wirtinger inequality on the mean-zero derivative $w'$ and Cauchy–Schwarz with $\int w^2=1$. This is the classical circle logarithmic Sobolev method with the quartic term retained. See [Weissler (1980)](https://www.sciencedirect.com/science/article/pii/0022123680900427) and [a direct proof on the circle](https://www.numdam.org/item/SPS_1987__21__173_0.pdf).

Integrate until convergence to uniformity. The bounds on $K$ give
$$
D(f)\le\frac12\int_0^{J(f)}\frac{dv}{\max(v,1+v/12)}=B(J(f)).
$$
Heat regularization gives the same result for a periodic square root in $H^1$. Convolution cannot increase Fisher information by Cauchy–Schwarz on the score, and relative entropy is lower semicontinuous. Replacing the denominator by $\max(v,1)$ instead gives $z/2$ up to $z=1$, then $(1+\log z)/2$. This is at most $\frac12\log(1+ez)$ by concavity of $\log(1+ez)$ on $[0,1]$ and by $ez<1+ez$ thereafter.

Apply the new bound to posterior densities after rescaling the circle to $2\pi$. The mean posterior Fisher information is the sum of prior and mean likelihood information because the cross score integrates to zero. For finite outcomes this also follows by differentiating $\sqrt p\,\sqrt{P(y\mid x)}$ and summing the squared derivatives. Average by Jensen using concavity of $B$. For general outcomes work on finite partitions and take the supremum. This proves the result.

## Sharp large-budget constant by cutting the circle

The following companion bound is useful for large $z$. For every $0<\delta<2\pi$ one can replace $B(z)$ in the information inequality by
$$
\tfrac12\log\left[\frac{2\pi}{e}\left(z+\frac{\pi}{2\delta}\right)\right]
+\frac{\delta}{2\pi}\log2.
$$
To prove it for one density $f$ on $[0,2\pi)$, periodically extend it to the line, then multiply by a window $w$. Use $w=0$ off $[0,2\pi+\delta]$, $w=\sin^2(\pi x/(2\delta))$ on $[0,\delta]$, one up to $2\pi$, and the complementary cosine squared on the remaining interval. The translated windows sum to one over preimages of any phase. For a uniformly random shift of the cut this gives a line density with mean entropy at most $h(f)+(\delta/(2\pi))\log2$ by conditioning on the phase. Its mean Fisher information is $J(f)+\pi/(2\delta)$. The cross term vanishes in the sum over preimages, and the two root-window derivatives contribute $\pi^2/\delta^2$ on a fraction $\delta/(2\pi)$ of the circle. Use the real-line Stam inequality $h\ge\frac12\log(2\pi e/J)$ and Jensen on $-\log J$ over shifts and posteriors. Equivalently one can use the classical [entropy–Fisher bound](https://arxiv.org/abs/1902.08582) with no observations.

For uniform phase and constraint on mean likelihood Fisher information, denote the optimized measured information by $A_{\rm per}(z)$. The same optimum applies when constraining quantum Fisher information and optimizing the readout. Every additive circular noise channel with density $f$ can be realized by the translated real square-root wavefunction and position measurement, with the same Fisher information.

* At low budget the upper bound is $z/2+O(z^2)$. Circular noise of density $(1+\epsilon\cos\theta)/(2\pi)$ has $D=\epsilon^2/4+O(\epsilon^4)$ and $J=\epsilon^2/2+O(\epsilon^4)$. Choosing $\epsilon$ to fit the budget gives $A_{\rm per}(z)\sim z/2$.
* At high budget take $\delta=z^{-1/2}$ in the companion bound. Wrapped Gaussian noise of unwrapped variance $1/z$ has Fisher information at most $z$ by data processing and differential entropy at most the unwrapped value by the conditional entropy of the winding index. Consequently
$$
A_{\rm per}(z)=\tfrac12\log(2\pi z/e)+O(z^{-1/2}).
$$

The Holevo optimum from [Sensors.md](Sensors.md) on the same circle has the discrete Gaussian entropy with second moment $z/4$. At large $z$ it is $\frac12\log(\pi e z/2)+o(1)$ by Gaussian Riemann sums. Thus the difference **between the two optimized quantities** tends to $1-\log2$ nats, the constant already seen in Lu et al.'s comparison of bounds. For finite intermediate $z$ the optimal measured information remains open here. No claim of priority for the heat flow ingredients, the constant or the use of Gaussian noise is intended.
