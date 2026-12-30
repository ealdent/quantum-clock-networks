# When a false clock needs many cycles

A static table of four questions can disagree with **every** one-parameter clock at exact precision and still be very cheap to approximate. Here the relevant resource is
$$
 B=(\text{maximum absolute frequency in turns per unit})\,
   (\text{diameter of the chosen dates}).
$$
The product is unchanged by a change of time unit. No experimenter is given the dates. If a Hamiltonian uses angular units, divide its centered energy scale by $2\pi$.

Use the [five-pair design](UNDATED.md#four-settings-and-five-pairs). Set $0<\alpha<1$, $t=\alpha/4$, $C(x)=\cos(2\pi x)$, $S(x)=\sin(2\pi x)$, $c=C(t)$ and $s=S(t)$. For convenience subtract the date of $o$ and call the three other dates $u,v,d$.

| Pair | $oa$ | $ob$ | $ab$ | $od$ | $ad$ | Optional $bd$ |
|---|---:|---:|---:|---:|---:|---:|
| Required real correlation | $0$ | $c$ | $s$ | $0$ | $0$ | $0$ |
| Trial lag | $u$ | $v$ | $v-u$ | $d$ | $d-u$ | $v-d$ |

Let $E_j(B)$ be the infimum maximum entry error over all clocks within budget using the first $j$ pairs. The actual error in mismatch probability is $2p(1-p)$ times this. All lower bounds permit arbitrary probability distributions of signed frequencies. All upper bounds use three **positive** frequencies, hence have simple-ground implementations in four dimensions. Here and in the table, “signed” refers only to the locations of the frequencies. Weights are nonnegative.

## 1. A frequency budget and its exact arithmetic dependence

Write $\rho(N)=\min_{1\le q\le N,\ r\in\mathbb Z}|q\alpha-r|$ for integer denominators $q$. For $B\ge4$,
$$
 \boxed{\displaystyle
 \frac{1}{96}\left(\frac{cs}{16384}\right)^2
     \frac{\rho(3B)^2}{B^2}
 \ \le\ E_5(B)\ \le\ E_6(B)\ \le\
       \pi^2\frac{\rho(B/4)^2}{B^2}
 \ \le\ \frac{16\pi^2}{B^4}.}                                  \tag{1}
$$
The constants in the lower estimate are conservative. The two dilations of the argument of $\rho$ matter. Its jumps may be very large.

* At every rational $\alpha$ the error can be exactly zero with finite $B$. At every irrational $\alpha$ even an unbounded spectrum cannot attain zero error. [Lean equivalence](ModularTime/WindingIff.lean)
* At $\alpha=\sqrt2-1$ both errors are $\Theta(B^{-4})$. The same is true for every badly approximable $\alpha$, meaning $\inf_{q\ge1}q\min_r|q\alpha-r|>0$. Conversely a uniform lower bound of this order implies bad approximability by setting $B=4q$ in the upper estimate.
* More precisely, for irrational $\alpha$ let $\nu$ be the supremum of real $w$ such that $|\alpha-r/q|<q^{-w}$ infinitely often. Then for $j=5,6$,
$$
           \limsup_{B\to\infty}\frac{-\log E_j(B)}{\log B}=2\nu .
$$
For $w>\nu$ the lower estimate eventually uses $\rho(3B)\ge(3B)^{1-w}$, accounting separately for finitely many small denominators. For $w<\nu$ take the indicated subsequence $B=4q$. This covers infinite $\nu$ by taking arbitrarily large finite $w$.
* Replace the hard budget by requiring at least $15/16$ of the mass to satisfy it. The lower estimate is unchanged. In particular if the $p$-th moment of absolute cycles across the window is at most $M^p$, $p>0$, take $B=16^{1/p}M$ by Markov. Here $p$ denotes a moment order only.

This gives a way to state exactly how fast a finite counterexample loses force as the energy and time assumptions are relaxed. It is distinct from [estimating dates when the data really came from a clock](TAILS.md).

## 2. Construct the three-frequency approximation

For any integers $q,r$ with $1\le q\le B/4$, $0\le r\le q$, set
$$
 M=\lfloor B/(2q)\rfloor,\quad F=4Mq+1,\qquad
 u=1/4,\quad v=(Mr+t)/F,\quad d=1/(8q).
$$
Use frequencies $F-4q,F,F+4q$ with weights $1/4,1/2,1/4$. All are strictly positive, $B\le F$ and $F+4q\le4B$. The dates are in $[0,1/4]$. The **complex** correlation at lag $x$ is
$$
                 e^{2\pi i F x}\,\frac{1+C(4qx)}2 .
$$
Writing $e=(r-4qt)/F$ gives $4qv=r-e$. The $oa,od,ad$ entries are exact. The complex correlations on $ob,ab$ are their ideal unit phases times $1-D$, with $D=(1-C(e))/2$. The absolute complex correlation on $bd$ is $D$. In particular all real errors are at most $\sin^2(\pi e)\le \pi^2 e^2$. The symmetric weights cancel the linear phase error even on the sixth edge. Choose a minimizing denominator and a nearest integer. Finally Dirichlet approximation at $\lfloor B/4\rfloor$ gives the last inequality of (1). At rational $\alpha$ take its denominator and numerator.

Lean checks the [cosine identity](ModularTime/WindingThree.lean), [probability measure](ModularTime/WindingMeasure.lean), [frequency and diameter bounds](ModularTime/WindingUpper.lean) and [uniform fourth-power estimate using Mathlib's Dirichlet theorem](ModularTime/WindingDirichlet.lean).

## 3. Lower bound for any spectrum

Let $K(x)=\int C(fx)\,d\mu(f)$. Take any $0<\rho\le1$ such that $|q\alpha-r|\ge\rho$ for all integers $0<|q|\le3B$ and all integers $r$. Put
$$
               h=\rho/(4096B),\qquad T=cs h/4 .
$$
We prove that whenever $|K(d)|, |K(d-u)|\le1/8$,
$$
 \mathcal L=\int |z_v-c-s z_u|^2\,d\mu(f)>T^2/16,
                  \qquad z_x=e^{2\pi i f x}.                   \tag{2}
$$
In particular the first three entries cannot all be within $T^2/96$ of target. Indeed,
$$
 \mathcal L=2-2cK(v)-2sK(v-u)+2csK(u)
$$
is at most six times that maximum error. This proves (1) since $T^2/96<1/8$. If $\rho(3B)=0$ its lower bound is trivial.

**Local phase constraint.** At any frequency with residual at most $T$ in absolute value, choose its sign so that $S(fu)\ge0$. This changes none of its real correlations. Subtract $|z_v|^2$ from $|c+s z_u|^2$ using the real and imaginary coordinates. The result is $2cs C(fu)$ with absolute value at most $5T$. Hence $|C(fu)|\le5h/8$, $|1-S(fu)|\le5h/8$ and both coordinates of $z_v$ are within $h$ of $(c,s)$. Chord distance on the circle is at least four times the distance in turns to the nearest full turn. There exist integers $i,j$ such that
$$
 |fu-i-1/4|\le h,\qquad |fv-j-t|\le h.                         \tag{3}
$$
[Phase estimates](ModularTime/WindingPhase.lean) · [Residual to integer lifts](ModularTime/WindingResidual.lean)

**Only one wrap count.** Take two such signed frequencies $f,g$ within budget and let $m,n$ be the integers for $g$. The determinant of the true two-by-two product table is zero. Each product in the expanded determinant changes by at most $3Bh$ on rounding as in (3). Consequently
$$
 |4t(i-m)-(4mj+j-4in-n)|\le24Bh,\qquad |i-m|\le3B .
$$
This contradicts separation unless $i=m$. It follows that $|(f-g)u|\le2h$ and $|fu|\ge1/8$. For either $w=d$ or $w=d-u$ this implies $|(f-g)w|\le16Bh$ and therefore $|C(fw)-C(gw)|\le1/32$. For each such $f$ at least one of the two real numbers $C(fd),C(f(d-u))$ has magnitude at least $1/2$, since $|C(fu)|\le1/8$. [Determinant proof](ModularTime/WindingDet.lean) · [Common large coordinate](ModularTime/WindingGood.lean)

**Integrate the constraint.** Add the indicator of exceeding budget to $|z_v-c-sz_u|^2/T^2$ and call the result $A$. If its mean were at most $1/8$, choose a point $g$ with $A(g)<1$ and one of its two large coordinates, say $w$. At every $f$ we have $|C(fw)-C(gw)|\le1/32+2A(f)$. Integration puts $|K(w)|\ge1/2-1/32-1/4>1/8$, a contradiction. Subtracting the allowed tail cost proves (2). This proof only needs the budget on the four products with lags $u,v,d,d-u$.
[Integrated separation](ModularTime/WindingMass.lean) · [Penalty with arbitrary tail](ModularTime/WindingLower.lean)

Any probability measure on real frequencies has at least $15/16$ mass inside some finite budget for fixed finite dates. For irrational $\alpha$ the minimum at every such budget is positive. Thus an exact fit is impossible without **any** moment hypothesis. At $\alpha=\sqrt2-1$ take $\rho=1/(10B)$ since the conjugate product of $\sqrt2 q-(q+r)$ is a nonzero integer and the other factor is bounded by $10B$ in the only case of interest. [Finite truncation](ModularTime/WindingTail.lean) · [Arbitrary spectrum](ModularTime/WindingExact.lean) · [Explicit fourth-power obstruction](ModularTime/WindingQuartic.lean)

## 4. Why an exact decision need not be a finite list of inequalities

On every graph with two independent cycles the static body from [UNDATED](UNDATED.md) contains a continuous family for which membership in the exact orbit set is equivalent to rationality of $\alpha$ in $(0,1)$. To see this use the two paths with a common edge in the four-setting construction, or put the triangle $o,a,b$ on one cycle and $o,a,d$ on the other. Match the same vector at a shared vertex. Duplicate endpoint vectors on subdivided edges and use $o$ at extra vertices. The other prescribed edges are restrictions of the same full four-setting Gram table. The rational construction works for the entire table including $bd$, and periods separate repeated dates. The irrational obstruction uses just the indicated edges.

In particular the exact orbit set is a countable union of compact sets. Use at most $|E|+1$ frequencies and bound both dates and frequencies by each successive positive integer in (1) of [UNDATED](UNDATED.md). Yet for these graphs it is **not a countable intersection of open sets**, even relative to the static body. Its continuous inverse image would make the countable dense rationals a dense countable intersection of open sets in an interval, contradicting Baire's theorem. It also admits **no finite Boolean combination of polynomial inequalities** in the entries. On the displayed arc each such polynomial becomes a trigonometric polynomial in $\pi\alpha/2$ with finitely many zeros unless identically zero. This obstruction also covers finitely many auxiliary real variables with polynomial constraints by [real quantifier elimination](https://doi.org/10.2307/1969640). With at most one independent cycle the exact set is just the closed static body.

The examples concern ideal real numbers. A list of experimental digits does not decide rationality. The finite-budget bound and [repeated intervention cost](DEPTH.md) are the experimentally relevant versions. See [numerical checks](verification/undated.py) for fits at finite precision.

