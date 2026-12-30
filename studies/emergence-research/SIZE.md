# How large is the finite counterexample?

The failure in [finite-energy calibration](BUDGETS.md) is a worst case over the size of the clock. One can prove it on finite matrices with exactly opposite phases. It does **not** mean every practical clock is hard to calibrate.

For a concrete test, take the calibration budget and the prediction budget both equal to four in mean energy, Schmidt rank at most eight during calibration, and prediction at time $\pi/3$. The two finite models below have exactly the same ground, dimension and step $h$. They differ by one unitary change of presentation. They give **orthogonal predictions** on a single energy level affordable in both models. For every permitted calibration input their probabilities differ by at most the tabulated upper bound.

| Target discrepancy | Levels mixed or shifted | Total levels sufficient | Certified discrepancy below |
|---:|---:|---:|---:|
| 0.1 | 28 | 2,016,000,003 | 0.097693 |
| 0.01 | 253 | 182,160,000,000,003 | 0.009380 |
| 0.001 | 2,503 | 18,021,600,000,000,000,003 | 0.000934 |

These are **sufficient**, deliberately conservative sizes. The dimension is enormous even though the formulas specifying the two measurements are short. [size.py](verification/size.py) checks the modified slots and the error bounds by rational arithmetic, rounding square roots upwards. It never claims to allocate matrices of those sizes. At the opposite end, section 4 shows why arbitrarily small calibration discrepancy with nonvanishing prediction error in this model requires both an increasing ceiling and decreasing step.

## 1. Exact placement on the ladder

Use $H_{jj}=jh$, $0\le j\le N$, and weights $1,h,\ldots,h$. For the positive slot with **label** $x=(j-1)h$, the actual energy is $x+h$ and the squared coefficient of either leg at total $j$ is exactly
$$
          k(x)=1/(2+x).
$$
Take the two chains in [equations (2)–(3)](BUDGETS.md#1-a-construction-using-three-low-energies-and-a-distant-completion) with labels $b=1,a=2,c=4$ and integer $D>4$. Use a reciprocal integer step. In particular,
$$
        k(2)=\tfrac12(k(1)+k(4)),\qquad
        e^{-i(4+h)\pi/3}=-e^{-i(1+h)\pi/3}.
$$
The input in slot $2+h$ has true energy $2+h$ and mean rival energy $5/2+h$. The true evolution leaves it in that slot. The rival evolution sends it entirely into the slot of energy $D+h$. This last statement concerns the **true coordinates** of the output. No high energy was needed to prepare the input under either candidate.

Use any two strictly increasing chains of such labels with the indicated endpoints. Let $G$ be the set of their $M$ occupied indices and $d$ the largest downward step in $k$ along either chain. Choose $N$ with $Nh\ge4$ and $2j\le N$ for every $j\in G$.

## 2. A finite estimate with both boundaries

Write $l,J$ for the leg and interior amplitudes of a unit calibration input, and $l',J'$ for the amplitudes after applying both copies of the unitary (3). They satisfy $\|l\|,\|l'\|,\|J\|,\|l'+J'\|\le1$ by the isometry. At a positive total $s$ the squared coefficient of an interior pair is $h/(2+(s-1)h)$ for $s\le N$ and $1/(2N+1-s)$ above. If a pair touches $G$, then $s\le3N/2$. Thus the squared coefficient is always at most $h/2$ where needed. At most $2M$ interior pairs at a given total touch $G$. Cauchy–Schwarz and the bound two on the norm of the input difference give
$$
            \|J'-J\|\le\omega=2\sqrt{Mh}.
$$
For a Schmidt expansion of rank at most $r$ the sum of input amplitudes along each positive row of fixed total has modulus at most $\sqrt r$, by Cauchy–Schwarz for each product and then for the coefficients. Hence $\|1_G J\|\le\sqrt{r M h/2}$. The leg change is supported in $G$. Changing $J'$ back to $J$ costs at most $\omega(2+\omega)$ in squared norm. Changing the cross term costs at most $4\sqrt{rMh/2}$.

Let $z,w$ denote the sums of the two input leg amplitudes at the terminal labels $2,D$, respectively. The total squared norm of all such sums is at most two. For a first-moment budget $F$, $|w|^2\le2F/D$. The shift terms of the squared leg difference cost at most $2d$. The two remaining terms give exactly
$$
   (1/4-k(D))|w|^2+\tfrac16\operatorname{Re}(\overline z w).
$$
Combining these facts gives the elementary bound on the probability difference
$$
       \boxed{\quad
         2d+\tfrac13\sqrt{F/D}+F/(2D)
           +\omega(2+\omega)+4\sqrt{r M h/2}.
          \quad}
 \tag{1}
$$
For a $q$-moment budget replace $D$ by $D^q$ in the two denominators involving $F$. The upper boundary restriction on $G$ is needed for the interior estimate.

## 3. Choosing dimensions

For the table use $D=\lceil4/\epsilon^2\rceil$, $\rho=\epsilon/10$, and divide the two **intervals of $k$-values** into the least numbers of equal parts of length at most $\rho$. This gives $M$ before rounding. Choose $h=1/\lceil M(30/\epsilon)^2\rceil$ and round the inverse labels $x=1/k-2$ to the nearest multiple of $h$. The integer endpoints are unchanged. Since $|k'|\le1/4$, $d\le\rho+h/4$. The script checks distinctness and the actual maximum drop. Use $N=2(1+D/h)$.

For general fixed budgets, time $\pi/3$ and the same endpoints, the asymptotic prescription gives
$$
        D=O(\epsilon^{-2/q}),\quad M=O(\epsilon^{-1}),\quad
        h^{-1}=O(r\epsilon^{-3}),\quad
        N=O(r\epsilon^{-3-2/q}).
 \tag{2}
$$
Take $D$ sufficiently large on that scale, $\rho$ a sufficiently small multiple of $\epsilon$, and $h$ a reciprocal integer of order $\epsilon^2/(rM)$ with small enough coefficient. As $\rho\to0$ the two initial lengths in $k$ stay bounded below. All adjacent unrounded gaps in $k$ are at least $\rho/2$ eventually, so rounding does not cause collisions.

## 4. Necessary growth for any such construction

Use the same ideal finite model, a common $N,h$ with $0<h\le1$, ground ray fixed and an arbitrary change of presentation. No chain or hidden-slot structure is assumed. Suppose every pure probe of Schmidt rank at most $r\ge1$ obeying the calibration budget has discrepancy at most $\epsilon$. If some prediction at fixed $t$ with bounded true $p$-moment has trace distance at least a fixed $\tau>0$, then as $\epsilon\to0$
$$
         \boxed{\qquad Nh=\Omega(\epsilon^{-2/q}),\qquad
               h=O(\epsilon^2/r),\qquad
               N=\Omega(r\epsilon^{-2-2/q}).\qquad}
 \tag{3}
$$
The constants depend on $t,p,E,q,F,\tau$. In particular the first-moment example at fixed rank requires at least fourth-power growth in $1/\epsilon$, and (2) gives fifth-power sufficiency. The remaining power is open here.

**The height.** Set $D_0=R'-R$, $i:v\mapsto g\otimes v$, $K=i^*D_0 i$ and $B=(2-h+H)^{-1}$. With a common ground, $K=B'-B$. For any $s>0$ let $P_s$ restrict to true energies at most $s$. The two-sided Duhamel estimate of [PROBES](PROBES.md#1-upper-bound-from-identical-inputs) with a right-hand cutoff yields
$$
         \|(U'_t-U_t)P_s\|
                  \le (2+|t|)(2+s)^2 \|K P_s\|.
$$
Indeed $\|B\|\le1$ and the true evolution preserves $P_s$. By purification and the tail bound $2\sqrt{E/s^p}$, choose a fixed $s$ large enough that $\|K P_s\|\ge c>0$ whenever the prediction distance is at least $\tau$. For any product with the ground in the first factor, dilute the second factor by the ground as needed to meet the budget. The common ground implies $K g=0$. Explicitly, on $g^\perp$ use fraction $\min(1,F/\langle H^q\rangle)$ and restore homogeneity. Thus
$$
      \|(I+H^q/F)^{-1/2}K(I+H^q/F)^{-1/2}\|\le\epsilon .
$$
It follows that $c\le\epsilon\sqrt{1+s^q/F}\sqrt{1+(Nh)^q/F}$. This proves the height bound.

**The spacing.** For unit $v\in P_s$, put $x=i v$. The vector $R x$ is supported on sums of energy at most $s$. For $r\ge3$ partition its first-coordinate rows into groups of at most $r-2$ indices. This writes $Rx=\sum_{j=1}^L y_j$ orthogonally with
$$
             L\le\left\lceil (1+\lfloor s/h\rfloor)/(r-2)\right\rceil .
$$
Every vector in $\operatorname{span}\{x,y_j\}$ has rank at most $r-1$ and lies in the same sum range. Diluting by the ground pair as in [the energy cutoff proof](BUDGETS.md#5-with-all-entangled-probes-the-conclusion-reverses) adds at most one to the rank. This bounds the compressed norm on each such span by $C_{s,F,q}\epsilon$, and thus
$$
            |\langle Rx,D_0 x\rangle|
              \le C_{s,F,q}\epsilon\sqrt L .
$$
For $r=1,2$, take one row at a time. Each $y_j$ is then a product. The same matrix element bound follows by ordinary polarization on **each factor separately**, using (3) of [COMPARABLE](COMPARABLE.md#1-obtaining-a-weighted-resolvent-estimate) on vectors supported below $s$. Its proof is unchanged for a finite ladder. This bounds matrix elements between two normalized products by a constant times $\epsilon$ and gives $L\le1+\lfloor s/h\rfloor$.

Finally $\|D_0 x\|^2=\langle x,D_0 x\rangle-2\operatorname{Re}\langle R x,D_0 x\rangle$ by the two projection identities. Hence
$$
       c^2\le\|K P_s\|^2
          \le C'_{s,F,q}\epsilon\left(1+\sqrt{1+(1+s/h)/r}\right).
$$
The spacing and dimension bounds follow. The proof deliberately uses the shared ground. It does not assume any bound on the rival cost of predictions.

## 5. Verification and scope

The [Lean model](ModularTime/ProbeCertificate.lean) uses arithmetic chains with the same number $n$ of steps in each, integer $D$, grid $h=1/(mn)$ and $N=4(1+mnD)$. This simpler placement is larger than the optimized placement in the table.

* [DistantSlot](ModularTime/DistantSlot.lean) and [DistantPhase](ModularTime/DistantPhase.lean) give the exact endpoint rotation and the prediction with orthogonal outputs, including any common shift of the energy labels.
* [DistantChain](ModularTime/DistantChain.lean), [DistantQuality](ModularTime/DistantQuality.lean) and [DistantLimit](ModularTime/DistantLimit.lean) prove placement, the two chain bounds and existence of parameters for every positive tolerance and budget.
* [OccupiedCells](ModularTime/OccupiedCells.lean), [OccupiedInterior](ModularTime/OccupiedInterior.lean), [OccupiedRank](ModularTime/OccupiedRank.lean), [OccupiedCross](ModularTime/OccupiedCross.lean) and [LatticeLeg](ModularTime/LatticeLeg.lean) check the finite weights, the bounds for sums including the upper edge, the Schmidt expansion estimate and the leg change from individual slot weights.
* `ModularTime.Comparison.Probing.Lattice.separate` combines these results for every `Probe` satisfying the explicit coordinate conditions. The proof **assumes** a Schmidt expansion with the stated bounds, agreement of input arrays away from changed coordinates, the component norm and distant budget bounds, and the listed individual squared leg weights. It does not build a Hilbert tensor product from scratch or derive a Schmidt decomposition in Lean. Translating the physical test into those premises, (2)–(3) and the improved placement in the table are written proofs.

[probes.py](verification/probes.py) directly adds the normalized amplitudes at each occupied total, checks both boundaries and the probability inequalities on 192 seeded complex calibration inputs, and checks the exact slot dynamics numerically. The largest residual predicted overlap was below $2.4\times10^{-16}$, and the largest discrepancy in the leg identity below $5.3\times10^{-16}$. The same script checks a simple rational dimension certificate for the uniform arithmetic chains separately. At tolerance $0.01$ the latter gives about $5.14\times10^{25}$ levels, against $1.83\times10^{14}$ rounded up for the table. These are explicit existence bounds, not experimentally measured or minimal dimensions.

## 6. The missing power for changes that leave enough levels fixed

The exponent in (2) is **optimal for fixed rank** for a class containing the explicit construction. A common diagonal translation of all levels may first be removed on the output side of $T$, since it preserves both the comparison and the evolution law. Assume the common ground is fixed as a vector. Fix $a_0>0$. In a sufficiently long but fixed low-energy interval $[0,B]$ suppose

* $T$ fixes all basis vectors below $a_0$,
* among the positive levels up to $B$, at most $a_0/(8h)$ are changed.

Here $B$ depends only on the fixed prediction and budget parameters as specified below, never on $\epsilon$. The assumptions say nothing about the rest of $T$, including whether it changes the basis of the whole upper spectrum. The examples in section 3 satisfy them eventually with $a_0=1$ for each fixed $B$. The following proof uses **only product calibration**.

### A matrix estimate for a contraction

Let $V$ be a contraction on a finite-dimensional space, $0\le A\le I$ and
$$
          A-V^*A V\le\delta I,\qquad L=(I-VV^*)^{1/2}.
$$
Then for every positive integer $m$,
$$
      \boxed{\qquad
       \|L A^{1/2}\|\le m^{-1/2}
               +m\sqrt\delta\,\|I-V\|_2 .
                \qquad}
 \tag{4}
$$
Here $\|\cdot\|_2$ is Hilbert–Schmidt norm. In particular if the left side is bounded below by a positive constant then $\|I-V\|_2^2=\Omega(1/\delta)$. The proof uses only a telescoping sum and positivity, and does not require $V$ to be normal.

For $F=I-V^j$, commutation with $V$ gives
$$
 \begin{aligned}
      \|A^{1/2} F L\|_2^2
        &=\operatorname{Tr} A(F F^*-V F F^*V^*)\\
        &=\operatorname{Tr} (A-V^*A V)F F^*
          \le\delta\|F\|_2^2
          \le j^2\delta\|I-V\|_2^2 .
 \end{aligned}
$$
For a unit vector $x$, $\sum_{j=0}^{m-1}\|L(V^*)^j A^{1/2}x\|^2\le1$ by telescoping. Choose a term no larger than $1/m$. The norm of its vector differs from $\|L A^{1/2}x\|$ by at most $\|A^{1/2} F L\|_2$. This proves (4). [TraceContraction](ModularTime/TraceContraction.lean) and [TraceDefect](ModularTime/TraceDefect.lean) prove the matrix bound in Lean. In `contraction_defect` the argument `A` is a factor of the positive weight, `L L* = I - V V*` and the parameter `d` is the square root of the form error. The Frobenius inequality for all test matrices includes matrices with a single nonzero column. Defect operators and telescoping in a Stein equation are standard in operator theory. See for instance [Gwizdek, Kużel and Majdak](https://arxiv.org/abs/2611.20029) [C343-1]. The quantitative use of the trace against $I-V^j$ is the point here.

### The prediction error forces a large change on low energies

Use $c,s$ from section 4. Restrict to positive levels, since the ground is unchanged. Put $K_0=\operatorname{diag}(1/(2+(j-1)h))$ there. Then $K=T^* K_0 T-K_0$. Choose $B>\max(a_0,s)$ so large that $1/(1+B)<c/4$. Put $P=1_{0<H\le B}$, $Q=I-P$ on the positive sector, $V=PTP$ on $P$. Subtract the smallest retained eigenvalue of the ground slice and take the positive part,
$$
        \lambda_h=1/(2+(J-1)h),\qquad J=\lfloor B/h\rfloor ,
        \qquad A=(K_0-\lambda_h I)_+ .
$$
By (3) the ladder eventually extends above $B$. For $h\le1/2$, $\lambda_h\le1/(1+B)<c/4$. Now $A=K_0-\lambda_h I$ on $P$ and is zero outside it. Since $T$ is unitary and $\|P K P\|\le C_B\epsilon$ by product calibration,
$$
       V^* A V=P T^* A T P
           \ge P T^*(K_0-\lambda_h I)T P\ge A-C_B\epsilon I_P .
$$
Furthermore $\|K P_s\|\ge c$ implies
$$
       c\le C_B\epsilon+\lambda_h+\|Q T^* A^{1/2}\| .
$$
Indeed split the output into $P,Q$ and use $A\le I$. The last norm equals $\|L A^{1/2}\|$ by squaring and $P T Q T^* P=I_P-VV^*$. Thus (4) shows
$$
                    \|I_P-V\|_2^2=\Omega(1/\epsilon).
 \tag{5}
$$
In particular even without the fixed-level assumptions, many low directions must change in aggregate. A common time translation alone can also make the left side large, which is why this step by itself supplies no new dimension bound.

### Products on the unchanged levels measure that change

Let $J=\lfloor B/h\rfloor$ and let $Z$ be the fixed positive indices up to $J$. Use the unit vector $f_\theta$ equal to $e^{ij\theta}/\sqrt{|Z|}$ on $Z$ and zero elsewhere. Define
$$
    u_\theta=(\langle g|\otimes I) R(f_\theta\otimes f_\theta)
              =\sum_j a_j e^{ij\theta}|j\rangle ,
    \qquad
    a_j=\frac{\sqrt h}{2+(j-1)h}
             \frac{\#\{(k,l)\in Z^2:k+l=j\}}{|Z|}\quad(1\le j\le N).
$$
The product matrix element estimate of section 4, paired with $g\otimes v$ for arbitrary unit $v\in P$, gives
$$
         \|P(T^*-I)u_\theta\|\le C_B\epsilon.
$$
Here $T f_\theta=f_\theta$ exactly. An average in $\theta$ cancels all unequal frequencies, including those above $J$. Consequently
$$
         \sum_j a_j^2\|P(T^*-I)|j\rangle\|^2\le C_B^2\epsilon^2 .
$$
For $a_0\le jh\le B$ there are $j-1$ possible positive splits and at most $2a_0/(8h)$ have a changed index. At small $h$ at least $a_0/(2h)$ splits remain. Since $|Z|\le B/h$ this gives $a_j\ge c_{a_0,B}\sqrt h$. The lower indices are fixed. Therefore
$$
          \|I_P-V\|_2^2=\|I_P-V^*\|_2^2
                  \le C_{a_0,B}\epsilon^2/h .
$$
Combine with (5) to obtain $h=O(\epsilon^3)$. By (3),
$$
       \boxed{\quad
            N=\Omega(\epsilon^{-3-2/q}) .
            \quad}
$$
This matches (2) for fixed rank under the stated fixed-level hypotheses. For the table's $q=1$, fifth-power growth in inverse error follows within this class. A dimension-independent theorem without this hypothesis would have to account for coherent changes of many levels at once.

