# An exact parity recorder and a growing alphabet of permanent records

**Binary result.** In the [reduced exterior](README.md), a purely additive marker and memory can make the permanent sign of the memory exactly equal on solutions to a joint parity at a different section. The only coupling between the two is gravitational. This can preserve *every* likelihood ratio of the specified coherent and unread-projection hypotheses. The two sources overlap. Even the best possible test does not generally tell them apart with certainty.

**Many-value result.** With an independent old reader carrying internal correlations, the same gravitational nonlinearity can convert a conserved scalar marker into a permanent classical report with $N=1+\lfloor\Delta/(2048\epsilon R)\rfloor$ different messages at worst-case success at least $147/160$. The [upper bound](Transfer.md) has the same dependence on the gravitational scale. The lower bound allows engineered internal costs, spectral projectors and old correlations. It is not a claim that all such devices form spontaneously.

## 1. A pressure-compatible material response

Take any source section $R>a$. Choose the scale of a material contact as $2R$. This is a geometric calibration, independent of the trajectory and its orientation. Let
$$
 S(x)=\begin{cases}0&x\le0,\\ x^2(3-2x)&0<x<1,\\1&x\ge1.\end{cases}
$$
For an eigenvalue $m\in[H/2,H]$ of an internal observable use the rest action
$$
 m_r=m+(H-m)S(r/(2R)-1).
$$
Thus it is constant up to $2R$ and reaches $H$ with zero slope at $4R$. The law is continuously differentiable. On the ramp, $(1+x)S'(x)\le 2(1+S(x))$ since the difference is $2-6x+6x^2+2x^3\ge0$. Therefore $0\le r m_r'\le 2m_r$. An independent, nonnegative constant marker cost preserves this pressure restriction. At $4R$ all memory costs coincide. For $r>4R$ we may add any fixed positive operator $E$ of norm at most $H$ multiplied by $S(r/(4R)-1)$. The same pressure argument applies to the rise from $H$ to $H+e$. In the examples total action never exceeds $\Delta/2$.

This is a local rest-energy law, equivalently a dependence on the circumference or inverse material density of the ring. It contains no proper-length drive, controller or request for a readout. An exact flat part of a constitutive law is substantive. It evades the [analytic continuation obstruction](../../jt-classical/rigidity/README.md). One can use a smooth nonanalytic ramp with similar bounds. An everywhere analytic replacement has no exact plateau unless it is constant. The response here is specified at the effective level. A microscopic derivation of a contact with exactly this law is not assumed.

## 2. Exact binary transfer

Let $Z_A=+1,-1$ label a conserved marker with actions $0,d$, respectively. The two memory levels distinguish the sign of $X_M$, at costs $h/2,h$, using the ramp with $H=h$. The report $Z_M$ exchanges these levels. The earlier [two-angle construction](../../jt-memory/shell/README.md) has this logical algebra. From $4R$ onward take $E=h(I-Z_M)/2$. This acts within the memory alone. The maximum total action is $d+2h\le4h$.

Write $p$ for the dimensionless radial momentum at that radius. The magnitude of the relative phase in a marker sector of cost $q$ is
$$
 y(h,q)=\frac{1}{\epsilon}\int_R^{4R}
 \big[p_r(h+q)-p_r(h(1+S(r/(2R)-1))/2+q)\big]\,dr,
 \quad x(h)=y(h,0).
$$
For $\Delta/(\epsilon R)\ge 1024\pi/3$ we can choose $0<h\le\Delta/8$ and $0<d<2h$ so that
$$
 \boxed{x(h)=2\pi,\qquad y(h,d)=3\pi.}
$$
Indeed $\partial_j p_r\ge 2j/(\Delta r^2)$ by the [squared-cost kernel](Transfer.md). Integrating just from $R$ to $2R$ gives $x(h)\ge3h^2/(8\Delta\epsilon R)$. At $\Delta/8$ this exceeds or equals $2\pi$. At zero the continuous limiting phase is zero. Fix a root by continuity. Shifting every $j\in[h/2,h]$ by $2h$ multiplies the derivative by at least three, since $\partial_j p_r/j$ is nondecreasing. Thus $y(h,2h)\ge3x(h)$ and $y(h,0)=x(h)$. Another application of continuity gives $d$. Continuity follows directly from the regular compact range $j\le3\Delta/8$ including the zero-action limit. No integral duration was adjusted. The mass spectrum of the device is calibrated to the geometry.

On the first marker block the transport is scalar up to the relative phase $2\pi$. On the second it is proportional to $X_M$. Both statements hold with either sign of the radial momentum. Therefore at **every** section $T\ge4R$ the report pulled back to the source satisfies the operator identity
$$
 \boxed{U(T,R)^\dagger (I\otimes Z_M) U(T,R)=Z_A\otimes Z_M.}
$$
The entire subsequent generator commutes with $Z_M$. For either sign projector $P$, $(1-P)U(T_2,T_1)P=0$ throughout that end. Ideal repeated answers agree exactly for every state. Every retained channel has positive constant action at $r\ge8R$ and $v\le C r$ there for finite $C$. The proper length of the end is infinite by integration of $1/(Cr)$. No infinite collection of additional working readers is implied.

## 3. What is preserved and what is lost?

For any real $|\eta|,|\tau|<1$ put
$$
 \rho_\eta=\tfrac14(I+\eta Z_A Z_M)(I+\tau X_A X_M).
$$
The old state is full rank with both marginals maximally mixed. It can already predict the other system's $X$ sign with probability $(1+\tau)/2$. An unread measurement of $X_A$ gives $\rho_0$. For the two hypotheses the marginal display on the locked end is exactly $(I+\eta Z_M)/2$ or $I/2$. To see diagonality, trace over $A$ in the $Z_A$ basis. Only the two diagonal blocks contribute and their conditional transverse signs align after the calibrated transport. Further rotations about $Z_M$ preserve this diagonal form.

In the common eigenbasis of the two commuting parities with eigenvalues $i,k=\pm1$, the source weights are $(1+\eta i)(1+\tau k)/4$. Consequently the likelihood ratio against $\rho_0$ is $1+\eta i$. All statistical information about $\eta$ is in the sole sign $i$. In fact the entire family is recoverable statistically from that sign by sampling $k$ with weights $(1+\tau k)/2$ and returning the corresponding joint eigenprojector. This is a proof of statistical sufficiency, without asserting that the device physically re-prepares that state. All priors and decision costs on this family are allowed. For equal odds against $\rho_0$ the exact optimal success is
$$
 P=\tfrac12+|\eta|/4 .
$$
At $\eta=\tau=3/5$ it is **65%**, exactly the best joint test. The sign is permanent even on runs where it guesses poorly.

More strongly, for any joint state $\sigma$ invariant under $X_A\sigma X_A=\sigma$, the parity mean is zero by anticommutation. Thus **every** unread projection in this basis yields a fair locked sign with no knowledge of its old memory. Against the fixed $\eta=3/5$ source the same decision rule gives 65% for every such alternative. This does not promise a diagonal reduced state for every adversarial input. It proves the distribution and conservation of the sign. An unobserved interaction can simulate the projection, so this cannot diagnose objective collapse.

**Numerical existence check independent of exact tuning.** For $b=0.16,m=0.016,R=1,\epsilon=10^{-6}$ choose $h=0.001342913047,d=0.000511037034$. [check.py](check.py) gives the rigorous enclosures
$$
 x\in[6.282755,6.283616],\qquad y\in[9.424129,9.425427].
$$
It integrates in $u=1/r$, using that $p_{1/u}(j)/u^2=\int_0^j W(k,u)^{-1/2}dk$ decreases with $u$. For endpoint evaluations write $K=\Delta^2-4(1-Bu^2)j^2+j^4u^4$ and $z=j^2u^2/(\Delta+\sqrt K)$. Then $p=2\operatorname{atanh}z$ and $1\le\operatorname{atanh}(z)/z\le1/(1-z^2)$. Integer root brackets, rational subdivisions and a Machin-series enclosure of $\pi$ give both errors below 0.002 radians. Thus the coherent mean is at least $0.6(1-0.002^2/2)$ and every projected sign mean has magnitude at most $0.002$ by the half-sum of the two rotated unit vectors. This gives over **64.9999%** against the matching projection and over **64.949%** uniformly against projected states. For rounded constants the conserved population remains exact, but perfect diagonality and statistical sufficiency use the exact roots.

## 4. Many different messages through a single scalar coupling

This is a different source experiment. A conserved scalar marker value is to be learned by a reader whose *entire* old state is independent of that value. No initial record of the marker is needed in the reader. A permanently readable population in this section means one fixed sharp internal observable with zero ideal recheck errors and a diagonal reduced display.

Let $h=\Delta/8$, $D=1+\lceil\Delta/(\epsilon R)\rceil$, and $N=1+\lfloor\Delta/(2048\epsilon R)\rfloor$. Use marker costs and memory levels
$$
 \gamma_i=256i\epsilon R\quad(0\le i<N),\qquad
 m_k=h+hk/D\quad(0\le k<D).
$$
Then $0\le\gamma_i\le h$. Apply the ramp in §1 to $m_k$ with $H=2h$, and put $\lambda(r)=1-S(r/(2R)-1)$, so $m_k(r)=2h-\lambda(r)(2h-m_k)$. The marker and reader costs add. For the moment take one equal-amplitude memory vector. At the contact the signed phase in mode $k$ is
$$
 \phi_{i,\pm}(k)=\pm\frac1\epsilon\int_R^{4R} p_r(m_k(r)+\gamma_i)\,dr.
$$
Include both signs among the candidates, so the decoder requires no orientation bit. We show a single projective measurement can decode the index $i$ for all of them.

### Separation by curvature of the gravitational momentum

For $x=j/\Delta$, $A=1-B/r^2$, $b'=\Delta^2/r^4$, $Q=1-4Ax^2+b'x^4$,
$$
 p'_r(j)=\frac{2x}{r^2\sqrt Q},\quad
 p''_r(j)=\frac{2(1-b'x^4)}{r^2\Delta Q^{3/2}}.
$$
For $0\le x\le 3/8$, $0\le b'\le2A$, $7/16\le Q\le1$. The second derivative is nondecreasing since the sign for positive $x$ is that of
$$
3(2A-b'x^2)(1-b'x^4)-2b'x^2 Q\ge0 .
$$
Hence $p''_r(j)\ge2/(\Delta r^2)$ and $p'_r(j)\le(6/5)/r^2$ on the band. These estimates apply to the auxiliary endpoint $k=D$ as well. Order the candidates by signed coordinates $\xi=\pm(h+\gamma_i)$. For a pair $\xi>\xi'$ the phase difference has nondecreasing positive increments $d_k$ in $k$. For equal signs this follows by differencing $p'$ at the two marker values and using increasing $p''$. For opposite signs add the two derivatives and use $p'(j)\ge2j/(\Delta r^2)$. Consequently
$$
 \frac{h|\xi-\xi'|}{D\epsilon \Delta R}\le d_k
 \le \frac{12h}{5D\epsilon R}<\pi .
$$
The lower integral uses only $\int_R^{2R} dr/r^2=1/(2R)$ where $\lambda=1$. The upper bound uses $\lambda\le1$ everywhere.

For phases with nondecreasing increments in $[d,\pi]$ the absolute normalized overlap is at most $4/(Dd)$ by [summation by parts](Clock.md). Here this gives $32\epsilon R/|\xi-\xi'|$. For $N\ge2$ consecutive signed coordinates are separated by at least $256\epsilon R$. Thus overlaps at separation $n$ in this ordering are at most $1/(8n)$. The trivial $N=1$ case needs no decoder.

### One fixed decoder and permanent display

Let $V$ have the $2N$ normalized candidate vectors as columns, $G=V^\dagger V$. Since $D\ge2N$ for $N\ge2$, write $V=W\sqrt G$ with $W$ an isometry by extending the polar factor, and complete its columns to a basis. In this basis success on column $i$ is at least $|(\sqrt G)_{ii}|^2$. Indeed
$$
 1-|(\sqrt G)_{ii}|^2=\sum_{j\ne i}|(\sqrt G)_{ji}|^2
 \le[(\sqrt G-I)^2]_{ii}
 \le [(G-I)^2]_{ii}
 \le \frac{2}{64}\sum_{n\ge1}n^{-2}\le1/16 .
$$
The second operator inequality follows by scalar functional calculus. The final series bound follows by telescoping $1/n^2\le 2/n-2/(n+1)$. Merge both signs into one message. The matrix is a static choice of which material populations are to count as reports. Nothing performs an externally triggered decoding gate.

The following implementation makes the data and old correlations explicit. Denote the completed basis by $v_z$ and let $F_\ell v_z=v_{(z+\ell)\bmod D}$. Take independent uniform internal labels $\ell,c=0,\dots,D-1$, with $\ell$ visible and $c$ inaccessible. Write $T_c v_z=\exp(2\pi i c z/D)v_z$. In block $(\ell,c)$ conjugate the pre-contact memory cost by the **constant** $F_\ell T_c$. Use the old conditional memory state
$$
 F_\ell T_c\big[(1-\nu)|+\rangle\langle+|+\nu I/D\big] T_c^\dagger F_\ell^\dagger,\qquad \nu=1/50 ,
$$
where $|+\rangle$ is uniform in the mode basis. These labels are part of a single reader. They do not condition on the marker, choose a radius or change during a run. The joint state is full rank and independent of the input. It has a large preexisting correlation resource. Averaging over $c$ dephases in the display basis. Averaging next over the cyclic shifts $\ell$ makes the old single-register memory exactly $I/D$. Both labels are also maximally mixed. The relative label is obtained by subtracting $\ell$ from the display index modulo $D$.

At $4R$, trace out $c$. The finite character sum makes the display exactly diagonal in the basis $|\ell\rangle\otimes F_\ell v_z$. The weights are the pure decoder probabilities mixed with the uniform noise, so the worst success is at least $(49/50)(15/16)=147/160$. From $4R$ onward use the fixed spectral cost $E$ diagonal in this same basis with distinct values for the displayed outcomes in $[0,h]$, independent of $c$. Total action is at most $4h=\Delta/2$. The pressure bound holds, and every spectral projector commutes with all end transfers. The subsequent marginal remains diagonal because the generator depends only on the marker and this visible basis. The same proper-length proof as for the binary device applies.

For the numerical geometry with $R=1$, the conservative guarantee is **71 messages** at over 91.8% each, with $D=144001$. This is an existence construction, not a simulation of a device that large. The extra local structure, old correlations and ability to resolve shrinking physical energy splittings are substantial. The terminal sign or population is permanent under the specified isolated dynamics. Neither an endless supply of working readers nor fault tolerance against environmental noise follows.

## 5. Verification boundary

[Record.lean](Record.lean) verifies the ramp and pressure estimates, kernel and curvature signs, intermediate-value calibration given phase bounds and continuity, exact trigonometric cancellation, sufficient-statistic weights and decoder inequalities. [Parity.lean](Parity.lean) proves the operator pullback from the two conditional block actions in a general ring, the anticommuting projection identity and the no-disagreement algebra. [check.py](check.py) checks the concrete binary recorder by rational intervals and verifies additional finite identities. The continuous phase estimates, unitary realization, spectral decoding and asymptotic count are written arguments.
