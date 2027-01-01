# What a symmetric normal constraint would require

These obstruction theorems test specified domains and commutators. They do not assume a lower energy bound. They concern changes of slice **before** imposing the constraints.

## A pure metric theorem for a single ordinary lapse

Let \(v=\sqrt{\det q}\), \(y=\sqrt v\), using the normalized coordinate measure on the spatial three-torus. The lapse is one. Allow arbitrary positive metrics and any matter whose coupling leaves the metric kinetic symbol unchanged. Ask for a common complex linear test space with a positive semidefinite inner product, invariant under a symmetric normal \(H\), all symmetric \(Y_f=\int f y\) for real smooth \(f\), and one further symmetric configuration observable
\[
 F=\int \sum_{i=1}^3(\partial_i y)^2 .
\]
The coordinate derivatives in this test have a fixed background norm. Neither \(F\) nor the \(Y_f\) are required to be observables on the physical quotient. No symmetry of the metric, cyclic vacuum, particle representation, eigenstate, configuration measure, spatial generator, or commutation between two different lapses is assumed.

Write \(\delta_A B=i[A,B]\), \(s_n(x)=\sin(n x^1)\), \(Q_n=Y_{s_n}\). Require the double commutator prescribed by the ADM kinetic tensor only on the pairs \((Y_f,Q_n),(F,Q_n)\). Finally suppose that for some fixed nonnegative integer \(d\), every test \(x\) has a constant \(C_x\) with \(\|Q_n x\|\le C_x n^d\) for \(n\ge1\). For multiplication on positive metrics this follows with \(d=0\) and \(C_x=\|Y_1x\|\), since \(|Y_{s_n}|\le Y_1\). For an abstract representation, positivity of the inner product alone is insufficient for this order comparison.

**Result. The inner product vanishes identically.** In [NormalPure](NormalPure.lean) the test space maps to an arbitrary complex inner product space by a linear map \(j\). The proof allows a kernel. The theorem `MetricSymbol.no_state` rules out a normalized vector under the polynomial bound. `MetricSymbol.trivial` proves \(j=0\) under the order comparison.

### Where the obstruction enters

The [ordinary kinetic contraction](LORENTZIAN.md) gives \(\delta_{\delta_H A}B=2\Gamma(A,B)\) for configuration multipliers. [NormalSymbol](NormalSymbol.lean) proves this in the project's polynomial representation with arbitrary scalar interaction and cosmological constant. It also gives a way to require the same principal part in any other representation. The label convention identifies proportional integrated tests and represents the integrated unit by the identity. It imposes no additional symmetry or product relations on unrelated labels.

[NormalHalfSymbol](NormalHalfSymbol.lean) computes the rates by differentiating actual local expressions. The velocity of \(y\) under the *single* kernel contraction with \(Y_f\) is \(-3f/32\) at every metric, because the \(1/\sqrt v\) factors from the two derivatives of \(\sqrt v\) cancel the local volume. Applying the product rule to \(F\), then integrating by parts against a mode, gives
\[
 \delta_{\delta_H Y_f}Q_n=-\tfrac3{16}\int f s_n\,I,\qquad
 \delta_{\delta_H F}Q_n=-\tfrac38 n^2 Q_n .
\]
Thus \(B=-\frac83\delta_H F\) is one fixed symmetric operator and \(P_f=-\frac{32}3\delta_H Y_f\) is symmetric for each \(f\). They satisfy
\[
 \delta_B Q_n=n^2 Q_n,\qquad \delta_{P_f}Q_n=2\int f s_n\,I.
\]
Take the imaginary part of \(\langle BQ_nx,Q_nx\rangle\). Symmetry and Cauchy–Schwarz give \(n^2\|Q_nx\|\le\|Q_n Bx\|\). Iteration gives \(n^{2m}\|Q_nx\|\le C_{B^m x} n^d\), for each fixed \(m\). Choose increasing \(n_j\ge2\) with
\((j+1)n_j^{2(j+1)}\|Q_{n_j}x\|\le1\). The series
\[
 f=\sum_{j\ge0} n_j^{-2(j+1)}s_{n_j}
\]
defines a smooth function. Its doubled Fourier overlap at \(n_j\) equals \(n_j^{-2(j+1)}\). Now \(1\le 2\|P_f x\|/(j+1)\) for all \(j\) on a unit vector. See [the symmetric action](NormalAct.lean), [the iteration](NormalSqueeze.lean), [the full smooth-probe contradiction](NormalSparse.lean) and the [Fourier construction](ShearResponse.lean).

There is no limit of unbounded operators in this proof. One fixed smearing, chosen after the state, defeats symmetry. A fixed ultraviolet cutoff removes that step. A change of ordering or a subtraction that preserves the two displayed double commutators cannot fix the contradiction on the same invariant domain. Removing \(F\), defining it only as a form, changing the principal symbol or giving up the common invariant space changes the question. In particular the calculation leaves open a theory whose equal-time metric has too little regularity for \(F\).

## A separate scalar test using a densitized lapse

For \(H[ v ]\) the classical scalar velocity is its momentum. Let \(Q,P\) be one normalized scalar mode and its momentum, and \(H\) the candidate symmetric generator. Use \([Q,P]=iI\), \([H,Q]=-iP\), \([H,P]\psi=iF\) only on one common unit test \(\psi\). Write \(q=\|Q\psi\|,\ p=\|P\psi\|,\ z=\|QH\psi\|,\ h=\|H\psi\|\). The force vector \(F\) may contain arbitrary interactions, metric dependence and counterterms. [NormalVirial](NormalVirial.lean) pairs the velocity equation with \(P\psi\) and moves \(H,P,Q\) through the inner product once. [NormalForce](NormalForce.lean) eliminates \(p\), giving
\[
 1\le 2qp,\qquad p^2\le q\|F\|+h+2pz,\qquad
 \tfrac14\le q^3\|F\|+q^2 h+qz .
\]
If \(q\to0\) and \(qz\to0\), then \(\liminf q^3\|F\|\ge1/4\). An oscillator vacuum with frequency \(\omega\), \(q^2=1/(2\omega)\), \(F=\omega^2 Q\psi\), \(H\psi=0\) saturates the bound. The sign of the gravitational kinetic term never entered.

For arbitrary weights \(w_i\ge0,\ \omega_i\ge1\), [NormalTrace](NormalTrace.lean) proves
\[
 \sum_i w_i (q_i^2+z_i^2+\|F_i\|^2/\omega_i^4)<\infty
 \quad\Longrightarrow\quad \sum_i w_i/\omega_i<\infty .
\]
[NormalThree](NormalThree.lean) takes \((n+1,j,k)\) with \(0\le j,k\le n\), \(\omega=n+1\), \(w=\omega^{-2}\). Even this single face per shell gives the harmonic series. Thus one cannot have all three of the scalar on \(\psi\) and \(H\psi\) in mean-square \(H^{-1}\) and the force on \(\psi\) in mean-square \(H^{-3}\). The frequency norm on this cone is comparable to the Euclidean one. The proof uses precisely the weighted sums and does not need independence, Gaussianity, or a shrinking-mode hypothesis. Rougher distribution-valued fields are an important alternative. The result alone does not construct them or control their products.
