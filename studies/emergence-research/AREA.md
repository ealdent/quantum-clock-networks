# Can an unknown quantum state tell us the current area?

**Yes, under a sharp condition on high-frequency excitations.** One can infer the area of the symmetry orbits in polarized vacuum $T^3$ Gowdy gravity from the probabilities of one fixed binary field test per harmonic. Neither the state nor a preparation date need be supplied. No finite detector confined to a fixed set of harmonics suffices on this class. Even the ideal decoder is discontinuous at every allowed state.

Here area means the positive coordinate $t$ in the classical symmetry reduction, in units with spatial period $2\pi$ and fixed overall scale. The quantum variables are the two nonzero towers, with residual translations imposed. The area is an external parameter of the reduced dynamics. Inferring its value is a distinct question from deriving the existence of a time variable in an unreduced quantum theory.

## Reading rule

For each $k\ge1$ use the same oscillator conventions as [the calibrated launch problem](GOWDY.md). Set $h=1/k$, $y=\sqrt t\,q_{\rm raw}$, $X=\sqrt k\,y$, $Y=y'/\sqrt k$ and $[X,Y]=i$. Work with the cosine member of each pair. Define
$$
 r_k(t)=\sqrt{1+1/(4k^2t^2)},\qquad
 e_k(t)=2\langle r_k X^2+Y^2/r_k\rangle-2 .
$$
This is four times the mean occupation relative to the instantaneous oscillator for the **scaled** equation. The unscaled metric energy has a momentum shear. They have different domains.

Assume a unit physical vector with strong first derivatives along the local Weyl lines and
$$
                 \sum_{k\ge1} k^3 e_k(s)<\infty                         \tag{1}
$$
at *some* positive area $s$. This condition propagates both ways. It allows arbitrarily large finite changes, entanglement between modes and non-Gaussian inputs. There is no common bound in (1). A fixed choice of canonical variables and their normalization is essential.

Use the binary effect obtained by compressing $(I+\cos X)/2$ to the translation-fixed subspace. Its yes probability is $p_k$. Although one cosine quadrature depends on the spatial origin, the compressed effect is physical on this subspace. Equivalently the expectation is unchanged under averaging over the origin. This experiment differs from the radial threshold in [GOWDY](GOWDY.md).

Let $p_0=(1+e^{-1/4})/2$ be a **constant**, not a zero mode. Then
$$
    S_N=\frac{\sum_{k=1}^N k(p_k-p_0)}{\sum_{k=1}^N 1/k}
       \longrightarrow \frac{e^{-1/4}}{64t^2},\qquad
    \widehat t_N=\sqrt{\frac{e^{-1/4}}{64S_N}}\longrightarrow t .        \tag{2}
$$
Use any default while $S_N\le0$. The formulas use probabilities. Repeating measurements or obtaining equivalent information is necessary. Each individual high mode need not be accurate to $o(k^{-2})$. Even a sparse sequence of large rescaled errors is allowed.

## Stronger separation statement and exact threshold

Write $f\sim_j g$ if $\sum k^{2j-1}|f_k-g_k|^2<\infty$. With $F(x)=(1+e^{-x/4})/2$, every observation satisfying (1) obeys
$$
               p\sim_2 F(1/r(t)).
$$
Two unrelated histories with equivalent panels therefore have the same current area. Error sequences in this same weighted space leave (2) unchanged.

Replace the exponent 3 in (1) by **any real** $p$ and impose it at the observed slice. The implication from equivalent panels to identical areas holds **if and only if** $p\ge3$. At $p<3$ take the same scaled massless vacuum at both candidate slices. Then
$$
             e_k(t)=\frac{(r_k(t)-1)^2}{r_k(t)}
                      \sim \frac{1}{64t^4 k^4}.
$$
The two vectors and all their fixed-apparatus laws are identical. This is also why the calibrated preparation in [GOWDY](GOWDY.md) lies outside (1). That experiment extracts its preparation date from a specific failure of stronger regularity. A regular history has no distinguished preparation date in the definition. Calling any other slice its preparation leaves the history unchanged.

The class at each area is nonempty even for every weight at once. Squeeze both oscillators in each pair to the covariance $\frac12\operatorname{diag}(1/r_k,r_k)$. The radial operation preserves the constraint and the Bogoliubov squares $(r_k-1)^2/(4r_k)$ sum. The resulting vector belongs to the very same physical Hilbert space. The different areas distinguish **domains within one representation**.

## Why the condition propagates

Write $P=2\langle X^2\rangle,\ Q=2\langle Y^2\rangle,\ R=\langle XY+YX\rangle$ as uncentered quadratic forms. Then $PQ\ge 1+R^2$. At a variable area $z$ the exact mode equation gives
$$
  P'=2R/h,\qquad Q'=-2r^2 R/h,\qquad R'=(Q-r^2P)/h .
$$
Put $E=rP+Q/r=e+2$ and $W=h^3/(4z^3r^3)$. Direct differentiation gives
$$
 E'=WR',\qquad (E-WR)'=-W'R,\qquad W'=-3h^3/(4z^4r^5).
$$
For $m=\min(s,t)>0$ let $C=1/(2m^3)+3|t-s|/(4m^4)$. Throughout the interval, $e(z)\le e(s)+Ch^3\max|R|$. Also $4+4R^2\le E^2$, so $a|R|\le e/2+a^2$ for $0\le a\le1$. Apply this at the maximum with $a=Ch^3$ to get
$$
                e(t)\le2 e(s)+2C^2h^6 .
$$
Only finitely many modes can fail $Ch^3\le1$. Thus (1) is preserved. In fact the same estimate works for every $p<5$. The proof does not require a uniform estimate at area zero.

## From the Weyl algebra to a bounded detector

Let $U(u)=\exp(iuX), V(v)=\exp(ivY)$. Only strong first derivatives on the input vector are required. Write $A=iX\psi$, $B=iY\psi$ for these derivatives at zero. Differencing the scalar Weyl relation in both variables gives $\Im\langle A,B\rangle=1/2$ without assuming products $XY\psi$ or $YX\psi$ exist. Inner products are linear on the right.

For arbitrary $r>0,b\in\mathbb R$ define
$$
 e(r,b)=rP+(Q-2bR+b^2P)/r-2,\qquad D=(r-ib)A+iB.
$$
Then $\|D\|^2=r e(r,b)/2$. The characteristic function $\chi(u)=\langle\psi,U(u)\psi\rangle$ obeys
$$
 2r\chi'(u)+u\chi(u)
   =\langle U(-u)\psi,D\rangle-\langle D,U(u)\psi\rangle .
$$
Multiply by $\exp((u^2-1)/(4r))/(2r)$, use the unitary norm bound, and integrate from zero to one. This proves
$$
      \left(\frac{1+\Re\chi(1)}2-F(1/r)\right)^2
                  \le \frac{e(r,b)}{8r}.                                \tag{3}
$$
With $b=0,r=r_k(t)\ge1$ this proves the panel estimate. Since $k^2(F(1/r_k)-p_0)\to e^{-1/4}/(64t^2)$ and $\sum 1/k$ diverges, distinct areas cannot be equivalent. For the estimator, the absolute weighted contribution of the error to $S_N$ is at most
$$
    \sqrt{\frac{\sum_{k\le N}k^3|p_k-F(1/r_k)|^2}{\sum_{k\le N}1/k}} .
$$
The reference contribution converges by weighted averaging. Lean also proves the power-only implication using $(P-1/r)^2\le3e$ eventually.

## Why inference has no uniform finite experiment

Fix any allowed vector $\psi$ at $s$, any other $t$, any integer cutoff $K$ and any norm neighborhood of $\psi$. There exists a vector $\phi$ at $t$ satisfying the same weight condition inside that neighborhood, giving **exactly the same responses on all the first $K$ modes**. The two vectors can be connected by a unitary commuting with every Weyl operator on that prefix. This covers joint measurements in its generated algebra.

The construction works more generally for any two summably squeezed references $(r_k,b_k)$ with $\sum ((r_k-1)^2+b_k^2)/(4r_k)<\infty$. Beyond a growing cutoff, apply the inverse of
$$
    (X,Y)\mapsto (X/\sqrt r,\ bX/\sqrt r+\sqrt r\,Y)
$$
for the first reference and the forward map for the second. The occupation numbers of the tail match exactly. The finite low-frequency charges may change by finite amounts. Choosing phases by positive vacuum overlap makes the tail unitaries converge strongly to the identity. The product estimate first works on words which are vacuum beyond a finite prefix, then on their dense span, and finally on the whole Hilbert space.

Consequently every area decoder on the allowed vectors is nowhere continuous in norm. For any two different areas, even a decision rule with strictly better than chance accuracy **on each individual input of both classes** fails if its yes probability is continuous. A single fixed test on any finite number of copies is continuous because $\psi\mapsto\psi^{\otimes n}$ is continuous and its effect is bounded. Random guessing gives the exact worst-case minimax error $1/2$. This result permits pointwise consistency as the experiment grows. A *numerical bound* on the energy budget changes the statistical problem.


## Prior results and the scope of the claim

The canonical transformation, the scaled wave, unitary implementability and short-wavelength estimates predate this work. [Corichi, Cortez and Mena Marugán, Eqs. (3.9)–(4.2), (6.12)](https://arxiv.org/pdf/gr-qc/0603006). The allowed momentum redefinitions and the additional test using the vacuum domain of the generator already appear in [Cortez, Mena Marugán and Velhinho, pp. 10–12](https://arxiv.org/pdf/gr-qc/0702117#page=10). A uniqueness result for a representation by itself gives no such state condition as (1).

Different **raw** position measures in the original quantization were already distinguished by Torre via high-mode support, including mutual singularity. [Section 5, Eqs. (5.13)–(5.17)](https://arxiv.org/pdf/gr-qc/0607084#page=12). The [scaled Schrödinger representation](https://arxiv.org/pdf/0710.0277#page=16) has equivalent Gaussian measures. The local gravity study (`GowdyRawObstruction` and `GowdyRawScalar` at the [pinned revision](GOWDY.md#what-was-known)) proves that the perfect raw reading, implemented by converting scaled observations with the label, is a scalar on every state. Here the test uses the identical scaled effect at every candidate area. Reconstructing it experimentally from raw metric data would require an independent calibration.

There is a general precedent for inferring geometry from the singular part of field correlations. [Saravani, Aslanbeigi and Kempf](https://arxiv.org/abs/1510.02725), [Kempf](https://arxiv.org/abs/2110.08278) and [Perche and Martín-Martínez](https://arxiv.org/abs/2111.12724) use different field, geometry or detector data. Adiabatic regularity and the Hadamard property are established concepts. [Junker and Schrohe](https://arxiv.org/abs/math-ph/0109010), [Gérard and Wrochna](https://arxiv.org/abs/1209.2604). The relatively weak sum (1) should not be identified with the full Hadamard condition. The exact real power threshold, its propagation, bounded fixed test and simultaneous discontinuity result are the specific candidates for comparison with further prior work. Priority remains open.

## Lean verification map

| Result | Source |
|---|---|
| Exact moment equations, transport, critical weight | [Moments](ModularTime/GowMoments.lean), [Drift](ModularTime/GowDrift.lean), [Propagation](ModularTime/GowPropagation.lean), [Weighted](ModularTime/GowWeighted.lean), [Budget](ModularTime/GowBudget.lean), [Threshold](ModularTime/GowThreshold.lean) |
| Position and characteristic bounds | [Position](ModularTime/GowPosition.lean), [Intrinsic](ModularTime/GowIntrinsic.lean), [CCR](ModularTime/GowCCR.lean), [Annihilation](ModularTime/GowAnnihilation.lean), [Characteristic](ModularTime/GowCharacteristic.lean), [Interference](ModularTime/GowInterference.lean), [Read](ModularTime/GowRead.lean) |
| Exact physical group, compressed effect, history | [Canonical](verification/GowdyCanonical.lean.in), [Coordinates](verification/GowdyCoordinates.lean.in), [Physical reading](verification/GowdyPhysicalReading.lean.in) |
| Actual physical input vectors and sharp iff | [Ground](verification/GowdyGround.lean.in), [Initial](verification/GowdyInitial.lean.in), [Admissible](verification/GowdyAdmissible.lean.in), [Regularity](verification/GowdyRegularity.lean.in) |
| High-mode substitutions and impossibility | [Tail](verification/GowdyTail.lean.in), [Masked](verification/GowdyMasked.lean.in), [Strong convergence](verification/GowdyStrongTail.lean.in), [References](verification/GowdyStandard.lean.in), [Exchange](verification/GowdyExchange.lean.in), [Limits](verification/GowdyLimits.lean.in) |
| Estimator and joint conclusion | [Mean](ModularTime/GowMean.lean), [Estimate](ModularTime/GowEstimate.lean), [Readout](verification/GowdyReadout.lean.in) |

The estimates are proved for vectors. General algebraic states and a measurement implementation are outside the formal result. The no-test theorem quantifies over continuous probability rules. Its finite-copy application uses the elementary continuity argument above. The Lean decoder uses totalized division and square root at finite cutoffs. This choice has no effect on its limit.

