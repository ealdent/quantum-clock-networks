# What spatial invariance and positivity determine

All statements below concern the existing half-density cylinder polynomial algebra \(P\) on the smooth three-torus, with complex functionals and real smooth smearings. Write \(B_f=\mathrm{field}(f)\), \(U=B_1\), and \(\langle f,g\rangle=\operatorname{avg}(fg)\). The average is normalized. The Lean namespace is `ADM.Quantum.HalfFock.Moments`. Import `HalfMomentsRigidity` for all results.

## Classification

Let \(\ell:P\to\mathbb C\) be algebraically linear, with \(\ell(D_Xp)=0\) for every smooth shift and every polynomial. Write \(W(p)=\mathrm{Variance.poly}(p)\), so \(W(p)(a^2)=\mathrm{moment}(a,p)\) is the existing centered Gaussian polynomial expectation at variance \(a^2\).

* There is a unique linear \(r:\mathbb C[T]\to\mathbb C\) with \(\ell=r\circ W\). Odd moments vanish and \(r(T^n)=\ell(U^{2n})/(2n-1)!!=:a_n\), with the empty product equal to one. Any complex sequence can occur before positivity is imposed.
* The actual algebraic span of all \(D_Xp\) equals \(\ker W\). This gives a linear isomorphism of spatial coinvariants with \(\mathbb C[T]\) and a factorization for any complex vector target. No closure is taken. The span contains \(U\) and excludes \(U^2\), so multiplication of representatives does not descend.
* Positivity \(\ell(p^*p)\in[0,\infty)\) for every \(p\) is equivalent to both finite Hankel tests
  \[
  \sum_{i,j\in S}\overline{c_i}c_j\,a_{i+j+d}\in[0,\infty)
  \qquad (d=0,1)
  \]
  for every finite \(S\subset\mathbb N\) and every complex coefficient family. Each admissible sequence gives a unique invariant positive functional.
* Equivalently, there exists a finite positive Borel measure \(\mu\) on \([0,\infty)\), with all powers integrable, such that
  \[
  a_n=\int t^n\,d\mu(t),\qquad
  \ell(p)=\int W(p)(t)\,d\mu(t)
        =\int \mathrm{moment}(\sqrt t,p)\,d\mu(t).
  \]
  The mass is \(\ell(1)\). The normalized states are exactly the probability mixtures. Square positivity implies positivity of the real part on every cylinder polynomial with pointwise nonnegative real part. Two such measures give the same functional precisely when all their moments agree. There is no assumption or conclusion that the representing measure is unique.

## A finite test for a single Gaussian

For a normalized invariant positive functional set \(m=\ell(U^2)\) and \(\Delta=\ell(U^4)/3-m^2\). Both are real and nonnegative. For **every** orthonormal pair of smooth smearings,
\[
\ell(B_f^2 B_g^2)-\ell(B_f^2)\ell(B_g^2)
=\Delta=\int(t-m)^2\,d\mu(t).
\]
Thus factorization of this single product for even one orthonormal pair forces \(\ell=\mathrm{moment}(\sqrt m,\cdot)\), including \(m=0\). The converse holds. An equal mixture of variances 1 and 4 gives \(\Delta=9/4\). Spatial invariance, normalization and positivity therefore leave the single Gaussian condition open.

## Proof outline

1. The Ward identity inserts \(A_Xf=X\cdot\partial f+\tfrac12 f\,\mathrm{div}\,X\). At \(f=1\), coordinate shifts supply every coordinate derivative. The previously proved algebraic uniqueness of the torus average and an induction keeping iterated \(D\)'s on the remaining factors show that the values on \(U^n\) determine \(\ell\).
2. For a smooth invertible \(F\), choose \(X^i=a/F^2\) along one axis. Then \(A_XF=(\partial_i a)/(2F)\). The same average theorem gives
   \(\ell(B_GB_F^m)=\operatorname{avg}(GF)\ell(B_{1/F}B_F^m)\).
   Taking \(F=t+\cos x_0\) for \(t>1\), \(V=B_{\cos x_0}\), gives the polynomial identity
   \(\ell(U(tU+V)^m)=2t\,\ell(V(tU+V)^m)\).
   For even \(m\), comparison of successive even coefficients starting at zero gives \(\ell(U^{m+1})=0\). No continuity of \(\ell\) is assumed. Wick recursion now produces the linear section \(T^n\mapsto U^{2n}/(2n-1)!!\). Algebraic dual separation proves equality of the kernel with the spatial span.
3. For a unit smearing \(f\) let \(L_f(T^n)=B_f^{2n}/(2n-1)!!\). For orthogonal unit \(f,g\), \(W(L_f(q)^*L_g(q))=\overline q\,q\), where conjugation acts on coefficients. For \(f=g\) the polynomial is independent of the chosen unit vector. Use the infinite smooth orthonormal Fourier family. Positivity of the sum of \(N\) probes gives \(N(A+(N-1)B)\ge0\) with a common diagonal \(A\) and off-diagonal \(B\). This forces \(B\ge0\). Multiplying each probe by a common extra orthogonal field supplies the shifted test \(T\overline q q\).
4. To prove sufficiency, subtract the global minimum of any real polynomial nonnegative on the half-line. A minimum at zero supplies a factor \(T\), and an interior minimum supplies a double factor \((T-b)^2\). The quotient stays nonnegative, including at the root by continuity. Degree induction with both Hankel tests gives positivity on every real polynomial nonnegative there. Apply this to \(W(p^*p)\), which is nonnegative at every \(t\ge0\) by the Gaussian norm formula.
5. On the half-line use the ordered vector space of real functions dominated in absolute value by polynomials. The Riesz extension theorem preserves positivity and all polynomial values there. Riesz–Markov–Kakutani on compactly supported continuous tests yields a Borel measure. To control loss at infinity, approximate \(t^n\) from below by \(\max(0,t^n-t^{n+1}/(k+1))\). The deficit from the prescribed moment is bounded by \(a_{n+1}/(k+1)\). Monotone convergence identifies every finite moment, including total mass.

## Lean entry points

| Module | Main results |
|---|---|
| HalfMomentsStep, HalfMomentsRadial, HalfMomentsOdd | Invariant.ext, Invariant.radial, Invariant.odd |
| HalfMomentsFactor, HalfMoments | factor, arbitrary_even, spatial_eq, coinvariants, factor_map, not_ideal |
| HalfMomentsBlocks, HalfMomentsPositive | poly_independent, Positive.off_diagonal, stieltjes_of_positive |
| HalfMomentsCone, HalfMomentsStieltjes, HalfMomentsHankel | OnRay.decompose, positive_iff, classification, Invariant.hankel, admissible |
| HalfMomentsExtension, HalfMomentsMeasure | Ray.compare, Ray.power_moments |
| HalfMomentsRepresentation | representation, states, mixture_eq_iff, Invariant.ordered |
| HalfMomentsRigidity | hankel_measure, spread_eq, rigidity, covariance_squares, one_pair, two_scales |

The only inputs about dynamics are the given half-density action, its Leibniz rule, and the existing Gaussian moment algebra. This classification does not imply that every such state extends to a positive representation of the full ADM observables or satisfies further normal constraints. No physical variance, time parameter, or dynamics is selected by it alone.
