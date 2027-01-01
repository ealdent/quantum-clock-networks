# The exact Hamiltonian difference above homogeneous data

Import `TorusMotionIdentityTest` for the full package or `TorusMotionIdentity` for the expanded formula. The declarations are in `ADM.Quantum.Motion`. Their common input is `hd : TorusAtlas.Ball s u.t d` for an actual `u : TorusAtlas.Atlas s c`. The branch condition \(c\ne0\) is part of the atlas. The homogeneous shear and momentum may both be nonzero. The comparison state need not satisfy the three total translation constraints.

## Notation and normalization

Erase only the wave sequences using `low d`. Let \(r=d.1\), \(z=u.\mathrm{core}(d)\), \(z_0=u.\mathrm{core}(\mathrm{low}(d))\), \(Q=g(z_0).q\), \(P=u.P(\mathrm{low}(d))\), \(X,B,V\) the fields `waveQ d`, `waveP u d` and `freeP d` respectively. The full normalized metric and shifted momentum are \(q=Q+X\), \(P+B\). The physical metric is \(e^{2r}q\). The clock Hamiltonian uses the factor \(-4/c\) multiplying `u.H`. All averages \(\langle\cdot\rangle\) use normalized torus volume in the coordinates of the chart.

`waveP_complement` and `waveP_mean` prove
\[
 B-e^{-2r}V\ \perp\ \text{all smooth flat TT tensors},\qquad
 \langle B\rangle=bI,\qquad b=\langle I:B\rangle/3 .
\]
In particular \(B\) itself can have a nonzero mean. The five homogeneous trace-free readings of \(B\) vanish. `waveQ_avg` and `freeP_avg` give zero component means of both free fields. `low_q_const`, `low_b_const`, `low_w_const`, `low_p_const` give constants in space, and `low_ric` gives zero scalar curvature at the comparison metric.

Define
\[
 \kappa_q(A,B)=(\det q)^{-1/2}
 \left[\operatorname{tr}(qAqB)-\tfrac12(q:A)(q:B)\right],\qquad
 \alpha=(2/c)e^{-r},\qquad k=\langle\kappa_Q(P,I)\rangle .
\]
Write \(\Delta\kappa=\kappa_q-\kappa_Q\). The tensor `slopeK` represents \(D_Q\kappa_Q(P,P)\) by the flat pairing. `slopeK_jet` proves the derivative for actual smooth metric variations at fixed symmetric \(P\). `restK_zero` and `restK_jet` prove vanishing value and first variation of
\[
 \mathcal R=\Delta\kappa(P,P)-D_Q\kappa_Q(P,P)[X] .
\]
The linear term has zero average by `avg_slopeK`. This justifies its subtraction even for a nonzero homogeneous momentum.

## Elimination of the mean trace

Let \(A\) denote `waveTerms u d`,
\[
 A=\langle\kappa_Q(B,B)\rangle-\langle \sqrt{\det q}\,R(q)\rangle
 +\langle\Delta\kappa(B,B)\rangle
 +2\langle\Delta\kappa(P,B)\rangle+\langle\mathcal R\rangle .
\]
For \(Y=e^{-r}(u.H(d)-u.H(\mathrm{low}(d)))\), `averaged_kinetic` and `averaged_trace` yield
\[
 Y=A+2bk,\qquad \alpha Y=3b+\langle X:B\rangle.
\]
Thus \(D b=\alpha A-\langle X:B\rangle\) and \(D Y=3A-2k\langle X:B\rangle\), where \(D=3-2\alpha k\). The estimate `denom_bound` gives \(|D-3|\le 3/400\) from the existing chart gauge estimate at equal momenta. In particular \(D>0\) and \(\theta=3/D\) satisfies \(|\theta-1|\le1/399\) on the whole ball.

`excess_identity hd` and `theta_coupling hd` give the exact formula
\[
 u.H(d)-u.H(\mathrm{low}(d))
  = e^r\left(\theta A+\frac{1-\theta}{\alpha}\langle X:B\rangle\right),
 \qquad \frac{1-\theta}{\alpha}=-\tfrac23\theta k.
\]
The second formula is useful near a vanishing homogeneous momentum. The sign of the mixed term follows from eliminating \(b\) in both equations.

## Pointwise constraints and one test for the mixed terms

Set \(m=P+B/2\), \(b_q(m)=2(\det q)^{-1/2}(qmq-\frac12(q:m)q)\). The function `scalarTest` is \(q-\alpha b_q(m)\). The theorem `scalar_wave hd` is the pointwise equation
\[
 B:(q-\alpha b_q(m))
 =-X:P+\alpha\left(\Delta\kappa(P,P)-\sqrt{\det q}\,R(q)\right).
\]
Define \(F_a=(P+B):\partial_aX\). The projected momentum equation `divergence_wave hd` gives
\[
 \partial_i B^{ij}
 =\tfrac12 q^{ja}\big(F_a-\langle F_a\rangle
                  -2(P+B)^{ik}\partial_i X_{ak}\big).
\]
The mean removal is essential away from zero charge. Neither right side involves spatial derivatives of \(B\).

Finally, `waveTest u d` is \(b_q(m)-b_Q(m)-\frac23 k X\). `excess_test hd` proves
\[
 u.H(d)-u.H(\mathrm{low}(d))=e^r\theta
 \left(\langle\kappa_Q(B,B)\rangle
 -\operatorname{coeff}(z,X)
 +\langle\mathrm{waveTest}:B\rangle+\langle\mathcal R\rangle\right).
\]
`curvature_wave hd` identifies `TorusStaticCurv.coeff z X` with the integrated curvature by its exact first-gradient expression. This package proves algebraic identities and the trace factor bounds. Positivity of the complete excess and the needed first-difference estimates require further analysis.

## Replay

Compile serially starting with `TorusMotionBase` available on the Lean path. One valid order is `TorusMotionIdentityBase`, `TorusMotionIdentityMean`, `TorusMotionIdentitySlope`, `TorusMotionIdentityConst`, `TorusMotionIdentityEquations`, `TorusMotionIdentityVector`, `TorusMotionIdentityAverage`, `TorusMotionIdentityDenom`, `TorusMotionIdentity`, `TorusMotionIdentityTest`. Each module passed `lean --trust=0 -DwarningAsError=true -j2` with local `.olean` output and a `#print axioms` audit of the public theorems.
