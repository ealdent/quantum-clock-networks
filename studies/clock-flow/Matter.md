# What can carry the reconstructed time?

[Study 26](README.md) · [The cones](LightCone.md) · [Localized records](LabMemory.md) · [Late detectors](Velocity.md) · [Continuous clock](TimePOVM.md)

Two compatible clock tests have given positive commuting generators $P,Q$. The energy in a chosen rest frame is $H=P+Q$, and the spatial translation generator in our sign convention is $K=P-Q$. What spectra are allowed? In particular, could the only objects be massless signals moving in opposite directions? Could a recurrent sequence of finite oscillators implement all the tests exactly?

Here are consequences with no assumptions about particle fields or scattering. Locality and standardness have substantial content beyond selecting a positive cone. Parts of this argument are familiar from relativistic field theory. For the modular reconstruction background and the attribution of spectrum addition to Wightman see [Borchers, Lemma IV.4.1](https://norlx65.nordita.org/~brandenb/print/Borchers00.pdf#page=34) and [the discussion preceding Theorem V.2.1](https://norlx65.nordita.org/~brandenb/print/Borchers00.pdf#page=43).

## Timelike excitations and tails

The joint spectral support $\Sigma$ of $P,Q$ is in the closed first quadrant. Only multiples of the vacuum have $P=0$ or $Q=0$, by [mixing of each null group](CausalLine.md). The joint spectral projection of either open axis therefore vanishes. This excludes a sector of pure massless waves. It does **not** exclude support touching those axes as a limit. There is nonzero spectral projection in the open quadrant, since the factor is nontrivial. Define, off the vacuum,
$$
m=2\sqrt{pq},\quad \theta=\tfrac12\log(p/q),\qquad
H=m\cosh\theta,\quad K=m\sinh\theta .
$$
A mass here is a spectral coordinate. An isolated one-particle shell need not exist.

Every positive mass occurring in the support comes with the full orbit $(e^s p,e^{-s}q)$, by the two opposite scalings. Also
$$
\Sigma+\Sigma\subseteq\Sigma .
$$
For a direct proof choose normalized vectors $A\Omega,B\Omega$ for bounded local $A,B$ in diamonds. Translate $B$ a spatial distance $r$ to the right by $\alpha_r=\operatorname{Ad}T(r,r)$. A translate of **any fixed** local operator converges weakly to its vacuum mean times the identity. Indeed its wedge ultimately lies in every $W(c,0)$ with $c>0$, whose intersection is scalar by the single-line argument. The operator ball is weakly compact and every limit has the same vacuum mean.

Consider $\psi_r=A\alpha_r(B)\Omega$. At each fixed translation $T(g)$, writing $\beta_g=\operatorname{Ad}T(g)$, locality allows us eventually to move the translated $B^*$ through the fixed factors. Thus
$$
\langle\psi_r,T(g)\psi_r\rangle
=\omega(A^*\beta_g(A)\alpha_r(B^*\beta_g(B)))
\longrightarrow
\langle A\Omega,T(g)A\Omega\rangle
\langle B\Omega,T(g)B\Omega\rangle .
$$
The norm tends to one. By the continuity theorem for characteristic functions the convolution of these spectral laws is supported on the closed set $\Sigma$. This extends to arbitrary unit vectors by local cyclicity and continuity. Choose vectors with laws concentrated in successively smaller neighborhoods of any two support points. The same closed-support argument gives their sum. Equivalently one can test with smooth functions supported away from $\Sigma$ and use Fourier inversion and dominated convergence throughout.

Adding a pair at the same mass $m$ and rapidities $\theta,-\theta$ gives a rest point of mass $2m\cosh\theta$. Therefore if $m_*$ is the infimum of positive masses, the support contains every point of mass at least $2m_*$ in the open quadrant. At $m_*=0$ it is the **whole closed quadrant**. For $m_*>0$, closure gives the threshold shell $m_*$ as support too. These are support statements. They give neither a stable particle at threshold nor absolute continuity of the mass variable.

## Why even the lowest energy interval has infinitely many states

Assume separability for the following spectral description. Use a finite faithful scalar measure for the joint spectral projections on the nonvacuum space, for instance a weighted mixture from a countable total set. In $(m,\theta)$ coordinates its null sets are invariant under translation of $\theta$. More explicitly, every translate is an equivalent measure since boosts conjugate the spectral projections. Average the translates against a strictly positive integrable density on $\mathbb R$. The average is still equivalent. By Fubini it has exactly the null sets of
$$
\nu(dm)\,d\theta ,
$$
where $\nu$ is the original mass marginal. Indeed a positive-length rapidity section has positive translated average from every initial rapidity, and a null section has none.

For fixed $m>0$, each half of $m\cosh\theta$ gives an absolutely continuous energy variable on $(m,\infty)$ with density proportional to $1/\sqrt{E^2-m^2}$. The meeting point has zero rapidity measure. The spectral type of $H$ off the vacuum is therefore exactly Lebesgue on $(m_*,\infty)$, of multiplicity at least two almost everywhere. Above $2m_*$ the multiplicity is countably infinite almost everywhere. To see this, take any rational cutoff $b>2m_*$. Infinitely many disjoint mass intervals strictly between $2m_*$ and $b$ have positive spectral measure. Their reducing sectors each have Lebesgue energy type on $(b,\infty)$. Use countably many $b$ decreasing to the threshold. These arguments do not assume an energy density for individual species.

The null generators have Lebesgue type on $(0,\infty)$ off the vacuum by the same change of variables, and infinite multiplicity by splitting the mass support. This does not make their joint law a two-dimensional Lebesgue law. A countable dense set of mass shells, for example, would be singular in two dimensions.

Thus a normalizable nonvacuum clock has no exact recurrence in the chosen inertial time. Its autocorrelation tends to zero by the Riemann–Lebesgue lemma. A component on the vacuum leaves a constant term. An exact stationary **normal** density matrix on the full bounded-operator algebra can only be the vacuum. Its nonzero eigenvalues would have finite-dimensional invariant spaces. A nontrivial thermal state on a specified subalgebra is a different matter.

This gives two useful resources. An arbitrarily small open energy band above threshold can house countably many logical states. The whole nonvacuum spectrum supports a [covariant reading of time](TimePOVM.md). A band can be used to store many states without making all of them individually accessible in a small room. See [Broadcast](Broadcast.md) for that distinction.

[SeparatedProduct](formal/SeparatedProduct.lean) checks the factorization of the limiting characteristic functions from locality and clustering. [MassShell](formal/MassShell.lean) checks spectral filling and the supply of distinct points below a cutoff from addition and the [boost law](formal/PositiveCone.lean). The representation theory, cluster input, probability continuity theorem and spectral multiplicity argument are written proofs. The particle interpretation in [Velocity](Velocity.md) makes additional assumptions.
