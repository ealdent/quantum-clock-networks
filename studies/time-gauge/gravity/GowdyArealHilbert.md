# Quantizing the gravitational mean and scale

This extends the [polarized vacuum reduction](GowdyArealReduction.md) on a marked three-torus. Up to this point the translation-invariant radiation space omitted the constant spatial mode and fixed the scale. Both are now quantum variables. Units in this representation have $\hbar=1$. We use a separate branch for each time orientation $\epsilon=\pm1$.

## The classical split fixes the mass

Let $R>0$ be the orbit area, $L>0$ the global scale, $T=R/L$, $u=T\phi_T$, $M=2\pi L$. Brackets here denote spatial means. Set

$$
m=\langle\phi\rangle,\quad p_0=\epsilon M\langle u\rangle,\quad
\ell=\log L,\quad \Pi'=\Pi_\ell-\epsilon M m^2/4.
$$

Use the normalized variables $Q=\sqrt R\,\phi$, $P=\epsilon L(u+\phi/2)/\sqrt R$ only after subtracting their spatial means. Write $z=(Q_c,P_c)$ for that centered field. The corrected extended canonical one-form, up to an exact differential, is

$$
\Pi'\,d\ell+p_0\,dm+\int P_c\,dQ_c\,dx
-\left(H_c(\epsilon,R,z,\ell)+\frac{\epsilon p_0^2}{2MR}\right)dR .
$$

[GowdyArealMixForm](GowdyArealMixForm.lean) and [GowdyArealMixPath](GowdyArealMixPath.lean) handle variation of both $L$ and $R$. [GowdyArealMix](GowdyArealMix.lean) checks the conjugate scale response and mean velocity against exact developments. Keeping the old scale momentum would lose a term when $L$ varies. Nonzero oscillator labels are unchanged by centering.

With $a=\log R$, $b=\log S$, the exact mean displacement is $p_0 \tau$ where $\tau=\epsilon(b-a)/M$. [GowdyArealMean](GowdyArealMean.lean) proves that the classical mean is bijective from positive times onto the real line exactly when its conserved velocity is nonzero. Homogeneous velocity zero is compatible with radiative dynamics.

## Joint Hilbert space

Let $\mathcal F_0$ denote the closed subspace fixed by one common spatial translation in the paired radiation representation. The space at a clock reading is

$$
\mathcal H=L^2(\mathbb R,d\ell;\ L^2(\mathbb R,dp_0;\mathcal F_0)).
$$

A single exact scale or exact momentum generally has no normalized state here. Correlations between all three variables are allowed. At almost every $\ell,p_0$ the evolution is

$$
(U_{ab}X)(\ell,p_0)=
e^{-i\tau p_0^2/2}\,V_\epsilon(e^{a-\ell},e^{b-\ell})X(\ell,p_0).
$$

* [Waves](GowdyArealHilbertWaves.lean) and [reverse orientation](GowdyArealReverse.lean) give the correct canonical transfer on every oscillator. [Probe](GowdyArealHilbertProbe.lean) compresses the site Weyl operator by the common translation projection and proves the same covariance on $\mathcal F_0$. Compression need not be unitary.
* [Fibre](GowdyArealHilbertFibre.lean) and [direct integral](GowdyArealHilbertDirect.lean) prove composition, joint strong continuity and invariance of the joint scale-momentum density. [Egorov](GowdyArealHilbertEgorov.lean) gives $U_{ab}^{-1} W(u,v) U_{ab}=W(u,v+\tau u)$ fibrewise for the mean.
* [History](GowdyArealHilbertHistory.lean) applies the [averaging quotient](GowdyHistoryQuotient.lean) in log area. Its evaluation at any reading is a surjective linear isometry. Every compatible family of slices determines exactly one class. The inner product and bounded readings have group-integral formulas on tests. This is the parametrized reduced system with the one residual spatial symmetry imposed. There is no claim here of averaging the full local ADM algebra.

## What the mode equations leave open

[Twist](GowdyArealHilbertTwist.lean) supplies an exact ambiguity. Multiply the propagator by $\exp(i\kappa (b-a)\ell)$. The composition rule and every fixed-scale Heisenberg observable survive. Conjugating the log-scale translation $X(\ell)\mapsto X(\ell-d)$ instead produces a relative factor $\exp(-i\kappa (b-a)d)$. At $\kappa=\pi$, $a=0$, $b=d=1$ the operators act differently on every nonzero vector. The difference is a sign, so a bare norm measurement misses it. One can distinguish operators through their complex matrix elements with a phase reference.

Thus this construction supplies a consistent phase choice. Matching a renormalized quantum generator for the conjugate scale, or showing which choices are physically equivalent after transforming the observables, requires additional work. The exact classical backreaction test above cannot fix a quantum phase by itself. See the [prior work and conventions](GowdyArealReduction.md) for context.
