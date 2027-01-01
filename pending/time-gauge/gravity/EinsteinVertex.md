# Spatial Einstein interaction on the three-torus

The entry point is `EinsteinVertex.lean` in `ADM.Quantum.EinsteinVertex`. The main test `triangle_limit` evaluates **actual scalar-curvature integrals of positive metrics**. For every integer \(n>0\) and log length \(s\), the mixed cubic coefficient of three explicit real TT waves is
\[
  e^s\,\frac{697}{100}\,n^2.
\]
The coordinates have period \(2\pi\). We use the normalized coordinate average, the action sign \(+\sqrt{q}R\), and no gravitational coupling or action prefactor. The unit-lapse ADM potential at vanishing scalar, self-interaction and cosmological term has the opposite sign (`curvature_sign`). The rescaling \(q\mapsto e^{2s}q\) gives the factor \(e^s\) exactly (`action_scale`).

## What the derivative measures

For a symmetric trace-free \(h\), let \(q(t)=I+t\eta(t)\), with \(\eta(0)=h\) and \(\eta'(0)=h^2/2\), using matrix products. `ExpJet` requires symmetry near zero and the project's spatial jet control on \(\eta\). `ExpJet.admissible_near` proves positivity on a neighborhood. The configuration's fallback value away from that neighborhood has no effect on the limits.

Write \(D=\sqrt q\,q^{-1}\) and \(G\) for the Levi-Civita connection. On the closed torus, the integrated Palatini divergence with connection argument \(G\) gives `gamma_gamma`,
\[
 \mathcal A(q)=\operatorname{avg}(\sqrt q R)
 =\operatorname{avg}\mathcal C(D,G,G),\quad
 \mathcal C(D,U,V)=D^{ij}
 (U^k{}_{i\ell}V^\ell{}_{kj}-U^\ell{}_{k\ell}V^k{}_{ij}).
\]
Here \(\sqrt q=\sqrt{\det q}\). The derivation retains the connection trace and applies to any admissible metric in the project chart. The exact factorization \(G=t\widetilde G\) leaves only first derivatives to compute. At \(t=0\), \(D=I\), \(D'=-h\), \(\widetilde G=\Gamma_1(h)\), and
\[
 \widetilde G'=\Gamma_1(h^2/2)-h\Gamma_1(h),
 \qquad
 \Gamma_1(h)_{kij}
   =(\partial_i h_{kj}+\partial_j h_{ki}-\partial_k h_{ij})/2 .
\]
The last product acts on the leading connection index. `ExpJet.cubic_limit` proves the two-sided limit
\[
 \lim_{t\to0}\frac{\mathcal A(q(t))-t^2Q(h)}{t^3}=C(h)
\]
by differentiating the normalized integral, with \(Q,C\) given by the actual contractions. The third-order coefficient is independent of higher metric terms.

`truncated_path` and `truncated_jet` verify \(I+th+t^2h^2/2+t^3h^3/6\). This is the exponential parametrization through the required order. The proof does not build a global analytic matrix exponential on the smooth-field algebra or claim exact unimodularity of the polynomial at finite \(t\).

`ordered A B C` differentiates only the second and third arguments spatially. `vertex` sums all six permutations. It extracts the \(xyz\) coefficient in \(C(xA+yB+zC)\), including repeated arguments, with \(\mathrm{vertex}(A,A,A)=6C(A)\). `mixed_limit` proves the equivalent test from seven uncorrected actions. Evaluate the truncated exponential at \(A+B+C\), subtract the three pair sums, add the three individual actions and divide by \(t^3\). The flat action vanishes and the quadratic terms cancel identically.

## Momentum and polarization checks

`LatticeTT.tensor p A a` is \(A\sin(p\cdot x+a)\). For a nonzero closed triple \(p+q+r=0\), `vertex_closed` gives the angular contraction times \(\sin(a+b+c)/4\). `mean_three` covers secondary resonances as well. The cosine phases \(a=b=c=\pi/2\) give a **negative** sine factor.

Take \(p=n(3,0,0)\), \(q=n(0,4,0)\), \(r=n(-3,-4,0)\) with polarizations
\[
 A=\operatorname{diag}(0,1,-1),\quad B=\operatorname{diag}(1,0,-1),\quad
 C=\frac1{25}\begin{pmatrix}16&-12&0\\-12&9&0\\0&0&-25\end{pmatrix}.
\]
All have squared contraction 2 and give unit wave norm by `LatticeTT.normalized`. The six angular factors at \(n=1\) are \(-8,-8,-9/2,-9/2,-36/25,-36/25\). Their sum is \(-697/25\). `angular_nsmul` proves quadratic scaling for any polarizations. `triangle_response` gives strict positivity on a punctured neighborhood for each fixed \(n,s\), with no uniform radius in \(n\).

For the project's fixed real polarization basis, `exists_pol_sq` gives a choice of the three indices with \(8V^2\ge(697n^2/100)^2\), by Parseval and Cauchy–Schwarz. `basis_response` gives that same channel for every phase, with mixed limit \(-e^sV\sin(a+b+c)\). The indices may depend on \(n\).

## Relation to the de Sitter calculation

[Maldacena and Pimentel, §2.4, p. 9, equations (2.8)–(2.9)](https://arxiv.org/pdf/1104.2846#page=9) use \(s=Ht_{\rm cosmic}\), a unit lapse, zero shift and exponential tensor parametrization. Their spatial term carries a factor \(1/2\) and the unnormalized spatial integral. Under those conventions multiply our per-cell coefficient by \((2\pi)^3/2\), before any separate coupling convention or time integral. The kinetic cancellation is a separate statement. This calculation establishes the spatial vertex and its scale dependence. It supplies no higher-order constraint reduction, nonlinear gauge quotient, state preparation, or time integration.
