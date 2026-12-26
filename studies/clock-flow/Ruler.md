# Five stationary readings give both coordinates

[Study 26](README.md) · [Geometry](LightCone.md) · [One line](CausalLine.md) · [Records](Messages.md)

The flat reconstruction defines translated wedges $W(u,v)$ and the modular dilation $D_s$. Suppose we are given a wedge $Y$ **known to be in that translation family** but we do not know its label. Can we measure the separation without supplying the velocity, mass or energy distribution of a test clock?

## A readout using one preparation

Take one fixed unitary $C$ belonging to the five algebras below. Let $\xi=C\Omega$ be a non-vacuum ray smooth for the translations and boosts. For each algebra $R$ read the Araki relative entropy
$$
S(R)=S_R(\omega_\xi\Vert\omega_\Omega).
$$
These are comparisons of the same two states restricted to different sets of observables. Use natural logarithms. Denote the five results by

| Algebra | Reading |
|---|---|
| $M$ | $z$ |
| $N_+=W(1,0)$ | $l$ |
| $N_-=W(0,1)$ | $r$ |
| $Y$ | $y$ |
| $D_{\log 2}\,Y\, D_{\log 2}^*$ | $b$ |

Then
$$
\boxed{\displaystyle u=\frac{z+y-2b}{3(z-l)},\qquad
v=\frac{2z-4y+2b}{3(z-r)}.}
$$
Both denominators are positive. The two numerator signs alone decide if the displacement is future-directed ($+\!, -$ with zeros allowed). For a future displacement the elapsed time in the chosen units is $\sqrt{-uv}$. In particular **three** readings suffice to decide the cone, with two calibration readings to obtain a duration. One unboosted loss is insufficient even if we know both calibration factors. It can vanish on a nonzero timelike future displacement.

This uses a prior promise about the family and access to the modular transform of $Y$. Relative entropy of an entire algebra is an ideal information quantity. These are five numbers, potentially requiring arbitrarily many preparations and measurements to learn. They do not constitute a five-shot device.

## Why the readout is independent of the excitation

For a unitary in $R$ the relative Tomita operator $S_{\Omega,C\Omega}$ is $C S_{\Omega,\Omega}$ on its core, hence the relative modular operator is $\Delta_R$. Thus
$$
S(R)=-\langle\xi,\log\Delta_R\,\xi\rangle .
$$
See [Panebianco, Lemma 3 and the following discussion](https://arxiv.org/pdf/1911.10136#page=6) for unitary perturbations, and [Ceyhan and Faulkner, equation (2.19)](https://arxiv.org/pdf/1812.04683#page=7) for the half-sided entropy sum rule. The affine law used here is an application of these established modular relations.

In the convention of [LightCone](LightCone.md), the rapidity group at $W(u,v)$ is
$$
T(u,v)D_s T(-u,-v)
= T\bigl(u(1-e^s),v(1-e^{-s})\bigr)D_s.
$$
Differentiate the imaginary part of its expectation at $s=0$ and multiply by $2\pi$. Writing $p=\langle P\rangle_\xi,\ q=\langle Q\rangle_\xi$, this gives
$$
S(W(u,v))=z-2\pi(up+vq). \tag{1}
$$
Both means are strictly positive by the single-line mixing result and positivity. Thus $z-l=2\pi p$ and $z-r=2\pi q$. The two remaining losses are $2\pi(up+vq)$ and $2\pi(2up+vq/2)$. Solving for $u,v$ proves the formula. Setting $(u,v)=(q,-p)$ exhibits the blind displacement for a single loss.

The common excitation exists. A finite set of translated right wedges contains a still smaller wedge, by choosing both coordinates larger than the respective maxima. A strictly interior diamond supports non-scalar bounded self-adjoint operators by cyclicity. Smear one by a smooth approximate identity in the translation and boost group supported sufficiently near the identity. All translates stay in the chosen wedges. Strong convergence ensures a non-scalar smear, and differentiation transfers to its compactly supported test function in operator norm. Exponentiation with sufficiently small nonzero coefficient gives a smooth unitary there. Separation rules out a vacuum ray for that unitary. This is an existence argument. In practice a known bounded search region can be used to choose the preparation in advance.

## Stability and a consistency test

Let $F=z+y-2b$, $G=2z-4y+2b$, $A=3(z-l)$ and $B=3(z-r)$. If every reading has absolute error at most $\epsilon$, use hats for measured quantities. Then
$$
|F-\hat F|\le4\epsilon,\quad |G-\hat G|\le8\epsilon,\quad
\max(|A-\hat A|,|B-\hat B|)\le6\epsilon.
$$
So $\hat F\ge4\epsilon$ and $\hat G\le-8\epsilon$ certify a future displacement. When $\hat A,\hat B>6\epsilon$,
$$
|u-\hat u|\le\frac{4\epsilon+6\epsilon|\hat u|}{\hat A-6\epsilon},\qquad
|v-\hat v|\le\frac{8\epsilon+6\epsilon|\hat v|}{\hat B-6\epsilon}.
$$
Near null directions use the coordinate intervals before taking square roots. Different allowed excitations must return consistent coordinate intervals. Inconsistency rejects the joint assumptions, including membership in the translation family and localization of the preparations. Agreement on finitely many preparations does not establish those assumptions.

[EntropyPlane](formal/EntropyPlane.lean), [TwoViews](formal/TwoViews.lean) and [RulerError](formal/RulerError.lean) prove the covariance identity, scalar derivative law, inversion, ambiguity and noise estimates. The local smooth-vector construction and the identification of the derivative with relative entropy are written.
