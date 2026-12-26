# The same clock at every resolution

[Study 26](README.md) · [Two readings](Distance.md) · [Continuum law](Continuum.md) · [Checks](checks/decimation.py)

A distance-optimal clock with $m$ interior layers has a natural way to forget some of them. Keep the endpoint readings. Collect consecutive interior layers into equal groups. A polynomial of the static operator gives the smaller optimal clock **exactly** on the occupied groups. This suggests an experiment for distinguishing a genuinely consistent family from individually good fits at several resolutions.

## 1. Which polynomial?

Use [the distance notation](Distance.md). Write $t=\cosh h$, $h>0$, $m=rs$. The operator
$$
T'=C_s(T)
$$
has ground value $\cosh(sh)$, and the rest of its spectrum remains in $[-1,1]$. The new positive law can be taken to be $\cosh(sh)I-T'$. It has exactly the old ground projector. Powers through $r$ still cannot connect the two ends, since $(T')^i$ has degree at most $si\le m$. Equally important,
$$
C_r(\cosh(sh))=\cosh(mh),\qquad C_k(C_s(T))=C_{ks}(T).
$$
The same endpoints therefore still attain the optimum. If the original clock was below the bound, even its operator shortfall in (3) of [Distance](Distance.md) is unchanged with these band limits.

There is uniqueness **among real polynomials of degree at most $s$ that keep the excited spectrum inside the unit band, with the upper ground convention**. On an optimal clock every point $x_j=\cos(j\pi/s)$ occurs because it is also a degree-$m$ extremum. If $p$ is such a polynomial, interpolate at these points:
$$
p(t)=\sum_j L_j(t)p(x_j)\le\sum_j |L_j(t)|=C_s(t).
$$
All $L_j(t)$ are nonzero of sign $(-1)^j$. Equality requires $p(x_j)=(-1)^j$ for every $j$, hence $p=C_s$. A smaller ground value above one gives a strictly smaller $C_r(p(t))$, so the unchanged nontrivial scalar endpoint weights would cease to saturate. This argument requires bounds only at the occupied extrema. Allowing arbitrary changes of the operator or of the reading algebra poses a different problem.

## 2. What is being grouped?

Let $w_j>0$ be the ground amplitudes in the scalar line and $w'_i$ the corresponding amplitudes at the coarser resolution with fixed $a$ and $mh$. Each endpoint is its own group. Interior group $i$ contains $(i-1)s+1$ through $is$. The cumulative law in [Distance](Distance.md) gives $(w'_i)^2=\sum_{j\in i}w_j^2$. Use the isometry
$$
Q_{ji}=\mathbf1_{\{j\in i\}}\,w_j/w'_i.
$$
In these ground-positive frames
$$
C_s(T_m)Q=QT_r,\qquad Qw'=w.
$$
Indeed, the coarse left-filtered vectors are exactly the fine ones at indices $0,s,2s,\ldots,rs$. Equation (6) of [Distance](Distance.md) identifies these with weighted prefix vectors. Their differences together with the last endpoint give precisely the columns of $Q$. The recurrence and the scalar weights determine the action there. Orthogonal combinations within each group may survive at other energies. Two stages of grouping give the same isometry as the single grouping by the product, since the intermediate amplitudes cancel. The same conclusion holds after transporting the physical frames of a code.

The effective operator changes in this statement. Simply deleting some sites of $H$ or projecting $H$ onto bins is a different operation. There is no elapsed external time in taking a polynomial.


## 3. A distribution independent of resolution

Keep $\sigma=mh>0$ fixed. For $0\le x\le1$ set
$$
K=\cosh\sigma,\qquad
D(x)=aK\cosh(\sigma x)+(1-a)\cosh(\sigma(1-x)),\qquad
F(x)=\frac{aK\cosh(\sigma x)}{D(x)}.
$$
The finite cumulative mass through the first $j$ interior layers is exactly $F(j/m)$ at every $m$. This is an interval with two atomic end readings, of masses
$$
a=F(0),\qquad b=1-F(1)=\frac{1-a}{1-a+aK^2}.
$$
Here $F(1)$ is the **left limit** before the last atom. On the open interval the density is
$$
\rho(x)=\frac{c}{D(x)^2},\qquad c=aK(1-a)\sigma\sinh\sigma . \tag{1}
$$
Indeed $F'=\rho$. For each grid take the inner masses to be integrals of (1) on its bins. Reading the bin containing $x$ couples this distribution to the finite one with displacement at most $1/m$. Thus no limiting exchange of an energy series with a probability integral is needed. Fixed positive endpoint weights prohibit a vanishing mesh of *all* the Born probabilities. A continuous interior and discrete endpoints coexist.

This gives a dimensionless longitudinal coordinate $x$. The physical distance per bin can be expressed in units of the gap scale as $h$. Grouping $s$ bins changes it to $sh$. If a calibration is additive for concatenated equal bins, and continuous under refinement to real widths, its value at any rational fraction of the interval is fixed by its full value. Continuity then fixes it everywhere. The full value and the naming of the ends are extra choices. A dimensional second, a record of traversal and an order for every system in a universe have yet to be explained.

The rescaled positive matrix $2m^2(\cosh(\sigma/m)I-T_m)$ has excited energies
$$
2m^2\left(\cosh(\sigma/m)-\cos(j\pi/m)\right)\longrightarrow \sigma^2+j^2\pi^2
$$
for each fixed $j\ge0$. The [continuum argument](Continuum.md) obtains these levels and (1) directly, and realizes every finite grid as a restriction of one spectral family.


[The Lean proof of composition](formal/Folding.lean) includes degree propagation for the grouped operator, its explicit spectral data and the operator identity on vectors. [OptimalFold](formal/OptimalFold.lean) proves the bound and uniqueness for filters specified by coefficients. [InnerMass](formal/InnerMass.lean) and [OneInterval](formal/OneInterval.lean) prove the derivative, endpoint and grid identities. The isometries and the eigenvalue limit above are written arguments. [The numerical checks](checks/decimation.py) compare the folded matrix with direct reconstruction and test the grouping isometries, including their composition.
