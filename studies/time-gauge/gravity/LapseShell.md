# A fixed pair of lapses detects failure of the weak normal algebra

The Lean entry point is `LapseShell.lean`. Names below are relative to
`ADM.LapseShell`. No ultraviolet limit is taken in the lapse arguments.
Only the spatial smearing of the *position* test has growing frequency.

## Two fixed operators

On a normalized spatial three-torus let \(v=\sqrt{\det q}\), \(b=q^{-1}\).
At a metric \(z\) write \(A(p)=\int p v\), \(J^{ij}(p)=\int p\,v b^{ij}\).
Consider real positions \(F_p=A(p)\) as multiplication operators on an
\(L^2(\mu;\mathcal F)\) representation with arbitrary Hilbert multiplicity.
Fix \(\psi\ne0\), \(\rho=\|\psi\|^2\) pointwise, and the smooth lapses
\[
 L=1+\cos x_0,\qquad M=\sin x_0 .
\]
Here \(L\) vanishes on one slice and \(M\) changes sign. No \(H_1\) or
continuum of distinct normal generators occurs in this result.

The following hypotheses are inconsistent.

* \(H_L,H_M\) are defined on the state and all \(F_p\psi\), and \(F_p H_N\psi\)
  exists for \(N=L,M\). Set \(U_N(p)=H_N F_p\psi\) and
  \(V_N(p)=U_N(p)-F_p H_N\psi\).
* The volume contact has the ADM value for some \(\kappa\ne0\),
  \[
  \operatorname{Re}\langle V_L(p),F_p\psi\rangle
    =-\tfrac38\kappa\int A(L p^2)\rho\,d\mu .
  \]
  Also \(A(L)>0\). This follows for positive metrics. With the symmetric
  weak double commutator convention the right side is minus one half of
  the double contact. `Torus.Smooth.double` checks the coefficient using
  `ADMVolumeSymbol`. The parameter \(\kappa\) may include \(\hbar^2\).
* Whenever \(Mp=Lq\), \(V_M(p)=V_L(q)\). This coincidence is weaker
  than asking for a pointwise or continuous velocity kernel. See below for
  a derivation from mixed commutators on a real cyclic sector.
* The state integral of \(\|v\|_{L^2_x}^2\) is finite against all three
  densities \(\rho,\|H_L\psi\|^2,\|H_M\psi\|^2\).
  Only against \(\rho\) also require finite integral of
  \(\|Lvb^{00}\|_{L^2_x}^2\). These are first moments of the indicated
  averaged squares. Ordinary multiplication domains for those squares
  suffice by Cauchy-Schwarz.
* The spatial weak form is correct. For any fixed normalization \(\beta\)
  write
  \[
   \mathcal B(p,q)=\operatorname{Re}\big(
     \langle U_L(p),U_M(q)\rangle-\langle U_M(p),U_L(q)\rangle\big)
   =\frac{\beta}{2}\int (A(p)D(q)-D(p)A(q))\rho\,d\mu ,
  \quad D(p)=-\sum_j J^{j0}(L\partial_j p).
  \]
  Indeed \(L\,dM-M\,dL=L\,dx_0\), and the actual spatial Lie derivative
  gives this \(D(p)\) by integration by parts. `Torus.Face.change_ADM`
  verifies the sign. If the spatial output tested against \(F_p\psi\)
  has the more general form \(A(q)Y+\beta D(q)\psi\), antisymmetrization
  cancels the same arbitrary fiber term \(Y\) before integration.
  `Torus.Face.bracket_of_output` only needs the full output to be in the
  Hilbert space. The skew form alone suffices, even with \(\beta=0\).

`Torus.Face.exact_pair` is the version for weak volume and flux data.
In it the volume and the tested column are linear functionals with
\(L^2_x\) bounds. The column is \(p\mapsto J^{00}(Lp)\).
`Torus.Face.two_positions` specializes to actual positive ADM metrics and
ordinary position domains, using the common map \(V_N(p)=V(Np)\).
`Torus.Face.pair_ADM` gives actual geometric double and spatial tests for
the real cyclic case. No vector \(H_L H_M\phi\) or \(H_M H_L\phi\) is used.

## Why the weak contact suffices on a real sector

For a real insertion \(G\) put \(y=G\psi\). On the indicated matrix
elements of symmetry, the real weak value of \([[H_N,F_p],G]\) is
\(-2\operatorname{Re}\langle V_N(p),y\rangle\).
A local kinetic symbol gives identical mixed values when \(Mp=Lq\),
since the contraction only sees \(Np\). For volume this dependence on
the product is the actual `Torus.Smooth.local_symbol`. If the \(y\)'s
are complex total and \(\langle V_M(p)-V_L(q),y\rangle\) is real for
the matched products, the vector differences vanish.
`Torus.Face.coincidence` and `pair_real` use exactly these assumptions.
The reality condition is satisfied, for example, by a conjugation fixing
the state, real test vectors and real normal outputs. Real cyclicity is
a genuine restriction. A mixed double commutator cannot on its own see
an imaginary current or a component orthogonal to all real tests.
The version with the velocity coincidence assumed needs no reality
or cyclicity condition and allows arbitrary auxiliary fibers.

## Proof on a single Fourier ray

Write \(c_n=\cos(nx_0)\), \(s_n=\sin(nx_0)\), \(Z_n=(F_{c_n}\psi,F_{s_n}\psi)\),
\(X_n=(U_L(c_n),U_L(s_n))\), \(x_n=\|X_n\|^2\) in the real Hilbert sum.
Bessel gives \(\sum\|Z_n\|^2<\infty\) and likewise for each sequence with
\(\psi\) replaced by \(H_N\psi\). These are the only uses of those three
state moments. The cosine and sine contacts add to a nonzero constant
since \(c_n^2+s_n^2=1\). Hence \(x_n=O(1+n)\) would contradict the
harmonic series by Cauchy-Schwarz.

Let \(+\) mean \(n+1\), and define
\[
 E_n=\big(U_M(s_n+s_+)-U_L(c_n-c_+),\
           U_L(s_+-s_n)-U_M(c_n+c_+)\big).
\]
The exact identities \(M(s_n+s_+)=L(c_n-c_+)\) and
\(M(c_n+c_+)=L(s_+-s_n)\) reduce \(E_n\) to the same combination of
the backward products \(F_p H_N\psi\). Thus \(\sum\|E_n\|^2<\infty\).
Additivity of the tested Hilbert vectors follows from the position and
linearity assumptions. The identity `Cayley.skew_eq` is
\[
 S_n=\mathcal B(s_n+s_+,c_n+c_+)
   =x_{n+1}-x_n-\operatorname{Re}\langle X_{n+1}+X_n,E_n\rangle .
\]
This is a difference identity, with no differentiability in the label.

Write \(B(p)=J^{00}(Lp)\). The spatial side on \(s_i,c_j\) is
\(\beta/2\) times the state average of
\(j A(s_i) B(s_j)+i A(c_j) B(c_i)\). For \(i,j\in\{n,n+1\}\)
division by \(n+1\) leaves products of two square summable sequences.
Consequently \(\sum |S_n|/(n+1)<\infty\). This step uses the additional
column moment. The necessary divergence still rules out any additional
errors summable with this same weight.

Fix \(N\), set \(h=N+1\), and sum up to an index maximizing \(x_j\) for
\(0\le j\le N\). Young's inequality bounds each increment by
\(h(|S_n|/(n+1)+2\|E_n\|^2)+(x_n+x_{n+1})/(4h)\).
The last terms absorb at most half the maximum. Hence \(x_N=O(N+1)\),
the contradiction above. See `budget`, `Array.line_failure`,
`Torus.Face.edge_sum` and `Torus.Face.bracket_series`.
Only the four specified skew entries per adjacent pair were needed.
This proof uses a one-dimensional ray in the physical three-torus.

## Other tradeoffs and stress tests

* With no square-integrable column, `Torus.Face.three` uses two
  spatial axes and three fixed lapses. Set \(L=(1+\cos x_0)(1+\cos x_1)\)
  and replace one factor by the corresponding sine for each \(M_i\).
  A bounded backward term and linear spatial growth suffice.
  `Torus.Face.two` instead uses one ray and a weighted Fourier moment
  implied by one spatial \(L^2\) derivative of volume.
* With \(1,\cos x_i,\sin x_i\) on all three axes, `Torus.fixed_lapse`
  gives infinitely many adjacent entries whose absolute bracket error
  exceeds any prescribed \(C(1+|k|_1)^2\), assuming the stated moments.
  `Torus.Smooth.metric` needs only the volume square moment at \(\psi\)
  in addition to the indicated position and spatial output domains.
  Positivity bounds the backward terms by the constant position.
  Low-mode spatial tests recover the required weighted inverse trace
  integrability in `Torus.Shift.trace_int`. No separate high-frequency
  regularity of a diffeomorphism action is used.
* `Array.necessary` gives the general threshold. For \(d>0\) active
  frequency directions, \(a\) a nonnegative integer, \(h=1+|k|_1\),
  assume square mass summable with weight \(h^a\), contact bounded
  away from zero and uniformly bounded backward terms. If the squared
  errors in the edge identifications are \(O(h^{d+a-2})\), the positive
  skew exceeds every \(C h^{d+a-1}\) infinitely often. In particular
  bounded errors and linearly growing spatial brackets conflict when
  \(d+a\ge2\). With \(a=2s\), this is the threshold \(d+2s\ge2\)
  for this argument. In three dimensions it permits errors of order
  \(h^{1/2}\) in vector norm. Young's inequality first gives
  \(x_k=O(h^{d+a})\), then contact would force weighted mass bounded
  below by a multiple of \(h^{-d}\). High lattice cubes contradict
  summability even at equality.
* The extra estimate on a single ray matters. In the abstract array
  inequalities, take one real component \(X_n=n+1\), \(Z_n=1/(n+1)\),
  zero backward and zero edge error. The contact is constant and the
  squared mass sums. The skew \(2n+3\) is linear, but its divided series
  diverges. This tests sharpness of the coarse argument only. It does
  not give a representation of the ADM constraints.

All results concern the local kinetic contact together with the required
normal-normal bracket. They do not exclude spatial covariance alone,
a symmetric kinetic operator alone, or a physical quotient lacking these
multiplication tests. A nonlocal current invisible to the mixed tests,
a smaller domain, or different position observables still require
separate analysis.
