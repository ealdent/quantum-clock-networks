# One simultaneous test after calibration

[Study 26](README.md) · [Derive the local model](Resonance.md) · [Exact threshold](Rivals.md) · [Noisy trials](checks/errors.py)

Pairs leave one choice of sign per unordered pair. On six sites that leaves 32,768 possible tables. Can a single **scalar** measurement rule out every table containing an inconsistent comparison? Yes, even with unequal strengths. Identifying the labels of the winning order is a different question.

Take the nonzero branch of [the pair experiment](Resonance.md). In calibrated coordinates the centered matrix is $B=ibS$, $b>0$, with $S$ real, skew, zero on the diagonal and $\pm1$ off it. There are $n$ positions besides the reference. A directed triangle means $S_{ij}=S_{jk}=S_{ki}=1$ for some three sites. Excluding these triangles is equivalent to an order. Such an order on the $n$ sites makes a **circle** when we include the reference. A forbidden triangle among comparisons and this allowed circle describe different objects.

## 1. At zero strength, one derivative counts every triangle

Give all sites the same normalized strength $r=b u$ and write $F=b z$ for the reference compensation with $x_o=1$. Then

$$ F=r\,\mathbf1^\dagger(I+i r S)^{-1}\mathbf1
=n r+r^3\sum_i\left(\sum_j S_{ij}\right)^2+O(r^5). $$

The expansion follows by the geometric series near zero. Skew symmetry kills all the odd powers of $S$ between identical real vectors. If there are $C$ unordered directed triangles then

$$
\sum_i\left(\sum_j S_{ij}\right)^2=\frac{n^3-n}{3}-8C.
$$

Sum $1+xy+yz+zx-\mathbf1_{i=j=k}$ for $x=S_{ij}$, $y=S_{jk}$ and $z=S_{ki}$ over all ordered triples. Each cyclic triple contributes 4 in each of six permutations. Everything else contributes zero. Each of the three quadratic sums is minus the squared row-sum norm. [Census.lean](formal/Census.lean) proves both the identity in ordered-sum form and the precise equality criterion. This coefficient test would require access to derivatives. The next test needs only one finite reading.

## 2. A finite setting

Choose $r_i=b u_i>0$ with $\theta=\sum_i\arctan r_i<\pi/2$. Exclude the raw calibration poles as before. Put all the loads on together and measure

$$
x_i=1-i_{\mathbb C}\sum_j S_{ij} r_j x_j,\qquad F=\sum_i r_i x_i,\qquad i_{\mathbb C}^2=-1 .
$$

This is a simultaneous linear system. The $i$ used as a factor below denotes the imaginary unit. The response is real since $F=v^\dagger(I+i\,\mathrm{diag}(v) S\,\mathrm{diag}(v))^{-1}v$ with $v_i=\sqrt{r_i}$. The inverse always exists under the budget, as proved below. In the reference experiment $F=-b\,t_o/(1+h t_o)$. Failure to set or observe the required reference counts as inconclusive.

* The maximum is $\tan\theta$, attained **only** by orders. Every order attains it.
* A sufficient test is $\tan\theta-F<m^3/4$, where $0<m\le\min(1,\min_i r_i)$. This conservative gap is independent of the number of sites at fixed minimum strength. The budget itself limits that number.
* For $n\ge3$ the exact test is $F>R$ with $R$ in [the two-term formula](Rivals.md). Pair calibration plus this setting takes $n+2\binom n2+1=n^2+1$ nonreference configurations. This counts one compensation value as a datum. Searching for that value and establishing error bars can require multiple trials.

[Inference.lean](formal/Inference.lean) joins the pair and simultaneous hypotheses to one listing usable for **all** local Hermitian probes on every finite payload. [Threshold.lean](formal/Threshold.lean) proves the sharp cutoff. The raw matrix normalization, instrument model and reliability of the data are separate physical inputs.

## 3. Why there is a universal maximum

For complex numbers set $[v,w]=\Im(\bar v w)$. For an arbitrary vector $y$ define

$$
J_S(y)=\sum_i r_i(2\Re y_i-|y_i|^2)
+\sum_{ij}r_i r_j S_{ij}[y_i,y_j]
=2\Re\sum_i r_i y_i-Q_S(y).
$$

Enlarge the real parts and the oriented areas to absolute values. Replace each $y_i$ by one of $\pm y_i$ in the right half-plane, choosing the upper ray on its boundary. This preserves the enlarged objective. A least slope among positive real parts then has nonnegative area with all other vectors. If all lie on the boundary, any one works. Remove this first vector $y$ of weight $r$. With a complex forcing $u$ in place of 1, its cross terms change the remaining forcing to $u+i r y$.

Induct on the remaining set. Its bound is $T|u+i r y|^2$, where $T$ is the tangent of its total angle. Adjoining the removed point gives

$$
r(2\Re(\bar u y)-|y|^2)+T|u+i r y|^2
=\frac{r+T}{1-rT}|u|^2
-\frac{r}{1-rT}|(1-rT)y-(1-iT)u|^2.
$$

All denominators are positive by the angle budget. Induction starts with the empty sum. This proves the bound for the enlarged problem and therefore $J_S\le\tan\theta$. In particular $Q_S(y)>0$ for $y\ne0$. Otherwise rotate the vector so one nonzero component has positive real part and scale it up. With absolute values on the real parts the objective would be unbounded even if the linear terms had previously canceled. Thus the linear equations are nonsingular. At their solution $x$, direct expansion gives

$$J_S(x+z)=F-Q_S(z).$$

For a transitive table, the two boundary values at the ends of the ordered list are $1-i F$ and $1+i F$. The product of the scalar steps is $\prod(1+i r_j)/(1-i r_j)=e^{2i\theta}$. Thus $F=\tan\theta$. [Angles](formal/Angles.lean) · [envelope](formal/Envelope.lean) · [objective](formal/Profit.lean) · [stationarity](formal/Response.lean) · [positive cost and existence](formal/Regular.lean) · [attainment](formal/Attainment.lean).

### Strictness and a short error argument

The difference from the enlarged objective bounds every individual term lost by discarding signs. Write $D=\tan\theta-F$.

1. Apply the enlarged bound at $x-2e_i$, which costs $4r_i$ in the original objective. The absolute real part correction at that coordinate alone implies $4r_i(1-\Re x_i)\le D$.
2. Suppose $S_{ij}=1$ but $[x_i,x_j]\le0$. At $x-i_{\mathbb C}r_i\Re(x_i)e_j$ the absolute area correction on this one comparison, minus the cost of the change, implies $r_i^2 r_j(\Re x_i)^2\le D$.

If $D<m^3/4$, step 1 gives $\Re x_i>1/2$ and step 2 makes every positive comparison strictly increase $\Im x_i/\Re x_i$. A triangle is impossible. [Stability.lean](formal/Stability.lean) checks the argument including ties. The proof does not require observing the individual slopes.

## 4. From imperfect pair data to a safe test

These are deterministic error allowances. A statistical procedure must justify simultaneous coverage of the inputs. We assume the solo calibration, reference conversion and the **applied strengths** are known. Uncertainty in them has to be propagated separately. Arbitrary model errors cannot be repaired by rounding the measurements.

Choose a candidate $h,b$ with $b>0$ and $m_0=h^2+b^2$. For one pair let the true entry before recentering be $a+i y$, with $m=a^2+y^2$. Let $f,g$ be the true pair readings at strengths $r,s$ in the units of [the calibration](Resonance.md). For measured $\hat f$ with error $\epsilon_f$,

$$
\begin{aligned}
R_r(f)&=\tfrac12[(2r-f)/r^2-2h+f m_0]=(a-h)-f(m-m_0)/2,\\
U_r&=|R_r(\hat f)|+\tfrac12|m_0-1/r^2|\epsilon_f\ \ge |R_r(f)|.
\end{aligned}
$$

Define $U_s$ similarly. Require $d=|\hat f-\hat g|-\epsilon_f-\epsilon_g>0$. Subtract the two equations and use the difference of squares to obtain

$$
|m-m_0|\le D_m=2(U_r+U_s)/d,\qquad
|a-h|\le D_a=U_r+(|\hat f|+\epsilon_f)D_m/2,
$$
$$
\big||y|-b\big|\le D_y=[D_m+(2|h|+D_a)D_a]/b .
$$

If $D_y<b$ at every pair the actual imaginary parts have definite nonzero signs. This does not give their labels from scalar data. Write $B/b=iS+E$ using their true signs. Then $\max_{ij}|E_{ij}|\le\eta$, where $\eta=\max_{\rm pairs}\sqrt{D_a^2+D_y^2}/b$ for a known zero diagonal. [CalibrationError.lean](formal/CalibrationError.lean) checks the component inequalities.

Use normalized simultaneous strengths $r_i$ again. Choose $\tau>1$ such that $\sum\arctan(\tau r_i)<\pi/2$. Put

$$
\epsilon=\frac{\tau}{\tau-1}\,\eta\sum_i r_i,\qquad \epsilon<1 .
$$

If a lower confidence bound $F_{\rm lo}$ for the actual normalized response obeys

$$\boxed{(1-\epsilon)F_{\rm lo}>R,}$$

then the **signs** are transitive. Indeed the ideal cost $Q_S$ is bounded below by $(1-1/\tau)\sum r_i|x_i|^2$ by positivity at strengths $\tau r_i$. The error in that cost is at most $\eta(\sum r_i)\sum r_i|x_i|^2$, by $2|x_i x_j|\le|x_i|^2+|x_j|^2$. At the true response $x'$ this implies $(1-\epsilon)Q_S(x')\le F'$. Trying $(1-\epsilon)x'$ in the *ideal* objective now gives $F_S\ge(1-\epsilon)F'$. [Noise.lean](formal/Noise.lean) and [Robust.lean](formal/Robust.lean) prove the bound. With the same allowance $F_S\le\tan\theta$ gives a consistency check.

## 5. What remains of the quantum prediction?

Let the centered kernel be $ibS+D$, with $S$ ordered and $\rho=\max_i\sum_j|D_{ij}|$. Thus $\rho\le nb\eta$ in the preceding convention. For a solution of this perturbed equation, replacing $x$ by $x+Dw$ restores the ideal links. The two faces at site $i$ are each shifted by $e_i=(Dw)_i$. If $W=\max_{i\ne o}\|w_i\|$, each shift is at most $\rho W$. Each ideal unitary therefore incurs error at most $2\rho W$ between the corrected faces. The reference faces are unchanged.

The unshifted faces have equal norms and differ by $2ib w_i$. Hence $b\|w_i\|$ is bounded by either face norm. Summing along the list gives $bW\le\|u\|+2n\rho W$ for the input $u$ at the reference. For $2n\rho<b$ the nominal product $V$ obeys

$$
\|V u-u\|\le\frac{2n\rho}{b-2n\rho}\|u\|.
$$

[LoopError.lean](formal/LoopError.lean) proves this for arbitrary payload dimension. A nominal product uniformly separated from identity on unit vectors can exclude a nearby resonance. Conversely a small residual need not give an exact fixed vector. Even a tiny scalar phase can remove one.

[The numerical checks](checks/errors.py) deliberately corrupt both couplings and readings. They also choose a compensating Hermitian reference for random three-level payloads, then test the residual against the *nominal* product. Large uncertainty can lead to an inconclusive result even for a genuinely ordered sign table.
