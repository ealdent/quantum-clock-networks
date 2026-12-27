# What could verify that an action took place?

**A stationary witness can identify which reversible coupling is physically present, including an omitted or substituted action. It cannot certify a past event.** The distinction survives a blind test. Keep the command fixed and let an inaccessible fault change the coupling. In the example below a separate display identifies the actual coupling perfectly at zero energy and with probability 91.36% in one full-rank equilibrium state. The display gets no command or fault wire. With the same calibration and readout, every law diagonal in the dial and acting on the allowed carrier degrees of freedom alone scores 25%.

There are costs. We supply a particular hardware partition, a shared calibration, and a restriction on which parts can interact. The equilibrium example also uses an ensemble assumption. Nothing is initialized to a prescribed display value. The construction has an exact reversal symmetry, and none of the proofs supplies an occasion at which a choice is made, a duration, or a rule for changing the command. These are statements about a finite model. No empirical or priority claim is intended.

## 1. Test the action independently of the intention

An action label is a pair of bits. Addition $\oplus$ is exclusive or, bit by bit. A command register $x$ and fault register $f$ select $b=x\oplus f$. The four possible relations act on two carrier qubits $S,T$ by

$$
P_{uv}=X^u Z^v,\qquad W_b=P_b\otimes P_b .
$$

$X$ exchanges the two levels and $Z$ reverses the sign of the second. The minus signs from exchanging $X$ with $Z$ cancel between the two carriers. Consequently $W_b W_d=W_{b\oplus d}$ and $W_b^\dagger=W_b$. The label $0$ means identity. At fixed nonzero $x$, $f=0$ implements the command, $f=x$ omits it, and the other two faults substitute a wrong action. Omission here means an identity link. Removing even the identity link is another test in Section 5.

The dial has two distinguishable configurations $L,R$. A separate reference qubit $A$ accompanies $S$ and another $B$ accompanies $T$. The Bell states of either pair are

$$
|j\rangle\!\rangle=(P_j\otimes I)(|00\rangle+|11\rangle)/\sqrt2,\qquad
F_j=|j\rangle\!\rangle\langle\!\langle j| .
$$

A common tag register holds $q$ without fixing its value. At $L$ the energy favors label $q$ on $SA$. At $R$ it favors $q$ on $TB$. A physical pointer $M$ with four positions $a$ favors the exclusive or of the two Bell labels. Its only contact is

$$
R_a=\sum_j F_j^{SA}\otimes F_{j\oplus a}^{TB}.
$$

Equivalently the pointer compares the signs of $X_S X_A X_T X_B$ and $Z_S Z_A Z_T Z_B$ with its two bits. The operators commute. This is an engineered multi-spin readout. We do not impose the pairwise locality of the [three-level trigger](../../clock-emergence/activation/trigger/README.md).

The whole law is one direct sum over the internal registers $q,x,f,a$. For fixed values the energy operator on dial and spins is

$$
H_a(V)=
\gamma\left[\Pi_L(I-F_q^{SA})+\Pi_R(I-F_q^{TB})\right]
+\lambda(I-Q_V)+\eta(I-R_a),
\qquad
Q_V=\tfrac12
\begin{pmatrix}
I& V^\dagger\\ V&I
\end{pmatrix}.
\tag{1}
$$

All three coefficients are positive and $\Pi_L,\Pi_R$ select the two dial configurations. $V$ acts on $ST$ alone, with identity on $AB$. For the four specified actions $V=W_{x\oplus f}$. Only the off-diagonal blocks depend on $x,f$. For the fault analysis we also allow any unitary $V$ on $ST$.

The link penalty has expectation $\lambda\|\psi_R-V\psi_L\|^2/2$ in amplitudes $(\psi_L,\psi_R)$. Exchanging the labels and taking $V^\dagger$ gives the same expression. In the four-action family the simultaneous exchanges $L\leftrightarrow R$ and $SA\leftrightarrow TB$ preserve the entire law, including the pointer and the tag. No end is a designated input. Each spin in either calibrated Bell pair is individually maximally mixed. The joint calibration is a substantial resource.

## 2. Exact verification and a bound for arbitrary unitary faults

Fix $q,a$. The common zero space of the calibration and pointer penalties is the span of the two states

$$
|L\rangle\,l_a,\quad |R\rangle\,r_a,\qquad
l_a=|q\rangle\!\rangle_{SA}|q\oplus a\rangle\!\rangle_{TB},\quad
r_a=|q\oplus a\rangle\!\rangle_{SA}|q\rangle\!\rangle_{TB}.
$$

$W_a l_a$ equals $r_a$ up to a sign. Tracing out $AB$ in $l_a$ gives $I_{ST}/4$. Thus

$$
c_a=|\langle r_a|V|l_a\rangle|
=\tfrac14|\operatorname{tr}(W_a^\dagger V)|.
\tag{2}
$$

**Zero energy in sector $a$ is possible exactly when $V=e^{i\theta}W_a$.** The link requires $V l_a$ proportional to $r_a$, equivalent to $c_a=1$. Equality in the matrix inner-product bound in (2) forces proportional unitaries, proving necessity even for entangling faults. Conversely the unique zero ray at fixed $q,a$ is then represented by

$$
\bigl(|L\rangle l_a+|R\rangle V l_a\bigr)/\sqrt2 .
$$

One can see why the references matter by writing $l_a$ as a coefficient matrix $L$ with rows indexed by $ST$ and columns by $AB$. Absorb the possible sign into the second template so its matrix is $W_a L$. The link condition becomes $V(xL)=y W_a L$ for two nonzero amplitudes $x,y$. Since $L L^\dagger=I/4$, multiplication by $4L^\dagger$ identifies the *whole* matrix $V=(y/x)W_a$. This argument works with any full row rank template. If the template has deficient rank, a unitary can instead act as the identity on its column space and as a different phase on the complement. Composing that unitary with $W_a$ passes the same test. Full row rank is necessary to identify arbitrary unitaries up to phase from one nonzero template.

For a general fault there need not be a zero ray in *any* sector. A pointer value alone is insufficient to certify an arbitrary unknown operation without energy information.

**Stability.** Set $\mu=\min(\gamma,\eta)$. Every normalized state in pointer sector $a$ has mean energy $E$ satisfying

$$
E\ \ge\
\frac{\mu+\lambda-\sqrt{\mu^2+\lambda^2+2\mu\lambda c_a}}{2}.
\tag{3}
$$

In particular, for $E\le\min(\mu,\lambda)$,

$$
c_a\ge \frac{2(\mu-E)(\lambda-E)}{\mu\lambda}-1 .
$$

To prove (3), let $P$ project on the two-state span above. Calibration and pointer terms are diagonal in the same Bell basis, so their sum dominates $\mu(I-P)$. Restricted to this span $P Q_V P$ has diagonal entries $1/2$ and off-diagonal magnitude $c_a/2$. Write $Q=Q_V$. If $t$ is the largest eigenvalue of $\mu P+\lambda Q$ with eigenvector $v$, applying $P$ and $Q$ to its equation yields

$$
(t-\mu)(t-\lambda)Pv=\mu\lambda P Q P v.
$$

For $Pv=0$, $t\le\lambda$ suffices. Otherwise taking the inner product with $Pv$ bounds the scalar on the left by $\mu\lambda(1+c_a)/2$. Solving the quadratic and using $E\ge\mu+\lambda-t$ proves the claim.

The bound is sharp at every overlap when $\eta\ge\gamma$. Choose $V=W_a\exp(i\theta W_d)$ with $d\ne 0$. All $W_d$ preserve the exclusive or of the Bell labels. Hence the parity-$a$ subspace is invariant and there (1) is exactly $\gamma(I-P)+\lambda(I-Q)$. Now $c_a=|\cos\theta|$. For a unit top eigenvector $p$ of $PQP$ on the two-state span, $p,Qp$ span an invariant space for $\gamma P+\lambda Q$. Its characteristic equation is the displayed quadratic with the scalar bound attained. If $c_a=1$, $Qp=p$ already gives zero energy.

## 3. Cost of a false report

For $V=W_b$, label each two-dimensional block by errors $u,v$ in the calibrated Bell labels. The two basis states have labels

| Dial | $SA$ | $TB$ |
|---|---|---|
| $L$ | $q\oplus u$ | $q\oplus v\oplus b$ |
| $R$ | $q\oplus u\oplus b$ | $q\oplus v$ |

The common parity is $s=b\oplus u\oplus v$. Choosing a basis sign to absorb the possible sign of $W_b$, the block is

$$
\begin{pmatrix}
\gamma\,\mathbf1_{u\ne0}+\lambda/2&-\lambda/2\\
-\lambda/2&\gamma\,\mathbf1_{v\ne0}+\lambda/2
\end{pmatrix}
+\eta\,\mathbf1_{a\ne s} I .
\tag{4}
$$

With $a\ne b$, either the pointer disagrees with parity and costs at least $\eta$, or at least one calibration error is nonzero. A single calibration error has smaller minimum cost than two. Both cheapest alternatives occur, by taking $u=v=0$ or $u=a\oplus b,v=0$. This proves the exact threshold

$$
E_*=\min\left(\eta,\ \frac{\gamma+\lambda-\sqrt{\gamma^2+\lambda^2}}2\right),
\qquad
\Pr[M\ne b]\le\frac{\langle H\rangle}{E_*}.
\tag{5}
$$

The probability bound holds in any state, since $H$ is block diagonal and dominates $E_*$ times the wrong-report projection. Mixing a correct zero state with a lowest-energy incorrect state saturates it up to probability one. The choice $(\gamma,\lambda,\eta)=(3,4,2)$ gives $E_*=1$. This improves (3) for these particular faults.

## 4. A full-rank example with no prescribed display

Use those coefficients and the equilibrium state proportional to $\exp(-\beta H)$ with $\beta>0$. This specifies a state of the complete assembly. No preparation, waiting, or thermalization process is deduced. Set $t=e^{-\beta}$. The three spectra of (4) before the display penalty and their statistical weights are

| Nonzero errors | Energies | Weight |
|---|---|---|
| 0 | $0,4$ | $A=1+t^4$ |
| 1 | $1,6$ | $B=t+t^6$ |
| 2 | $3,7$ | $C=t^3 A$ |

The total weight is $Z=A+6B+9C$. The four parity weights are $R=A+3C$ for the correct parity and $W=2B+2C$ for each wrong parity. Indeed $u=v$ gives the correct parity. For each nonzero $u\oplus v$ two pairs have a single error and two have both errors. The pointer gives relative weight $1$ to agreement and $t^2$ to each disagreement, so

$$
p=\Pr[M=b\mid x,f,q]=\frac{R+3t^2W}{Z(1+3t^2)}.
\tag{6}
$$

Since $R-W=(1-t)^4(1+2t+2t^2+t^3)$, this beats $1/4$ at every positive inverse temperature. At $\beta=\log 64$,

$$
p=\frac{18015018159190406}{19718299464275099}
\approx 0.91361926.
$$

All $q,x,f$ blocks have equal total weight. In this ensemble $M$ alone is uniform and statistically independent of the command alone. Even so, it identifies the actual action. A comparator of $x$ and $M$ estimates the fault as $x\oplus M$ with the same success. The pointer projectors commute with $H$, so ideal readout leaves these classical statistics intact. This is a stable observable, with no claim of a physical transition from blank to written.

**Remove the common calibration.** Replace $q$ by separately uniform, unobserved $q_L,q_R$. The parity in (4) acquires the extra offset $q_L\oplus q_R$. Averaging over it makes the report exactly uniform for every $b$. A common reference, even one with no known value, is doing real work. This parallels the [earlier study of correlated displays](../../jt-classical/copies/README.md). Those displays drew on old agreement signs. Here the resource is a shared calibration in the energy law.

## 5. Could a static substitute pass the same test?

Consider all laws retaining the calibration and pointer terms of (1), replacing the link by *arbitrary dial-diagonal terms* on $ST$, possibly depending on $x,f,q$ and acting on additional hardware. These terms cannot touch $A,B$ or $M$. Even very strong direct fields on the carriers are allowed.

At $L$, reference $B$ has no calibration term. It can shift the $TB$ Bell label by any $d$ by a Pauli (/ˈpaʊli/) operation. This operation combined with $a\mapsto a\oplus d$ preserves every term. At $R$ the same argument uses $A$. The two operations can be combined blockwise because the alternative has no dial off-diagonal terms. All four sectors therefore have identical spectra. **Both the Gibbs state and the normalized ground projector give exactly $1/4$ success**, separately at fixed $x,f,q$. The result also holds for any state proportional to a nonnegative function of this Hamiltonian with nonzero trace. On a finite spectrum any such function agrees with a polynomial by interpolation. A unitary shift commuting with the Hamiltonian commutes with that polynomial, so by cyclicity of trace all four shifted pointer projections have equal weight.

### How large must an extra coupling be?

Let $H_0$ be any alternative above, with common sector partition sum $Z_0$. Keep $M$ conserved and add $K$.

* **Any perturbation with $\|K\|\le\delta$.** Each ordered energy shifts by at most $\delta$ by the variational principle. Each sector partition sum lies between $e^{-\beta\delta} Z_0$ and $e^{\beta\delta} Z_0$. Thus $p\le 1/(1+3e^{-2\beta\delta})$. Matching (6) at $\beta=\log64$ requires $\delta\ge\log(3p/(1-p))/(2\beta)\approx0.41565$. A direct energy bias $-\delta$ for the correct pointer and $+\delta$ for the others attains the bound. It uses the forbidden direct contact.
* **Purely dial off-diagonal $K$ with $\|K\|\le\kappa$.** Each sector partition sum lies between $Z_0$ and $Z_0\cosh(\beta\kappa)$. Consequently
  $$
  p\le\frac{\cosh(\beta\kappa)}{\cosh(\beta\kappa)+3},\qquad
  \kappa\ge \frac1\beta\operatorname{arcosh}\!\left(\frac{3p}{1-p}\right)
  $$
  for $p\ge1/4$. The example needs at least $0.99790$ in these units. Its actual off-diagonal norm is $\lambda/2=2$, with $\lambda I/2$ included in $H_0$.

For the second claim, in one pointer sector set $D=-\beta H_0$, $B=-\beta K$ and $F(z)=\operatorname{tr}\exp(D+zB)$. Flipping the sign of the $R$ configuration gives $F(z)=F(-z)$, hence $F'(0)=0$. Differentiating the matrix exponential twice under the trace gives, with $Y=D+zB$,

$$
F''(z)=\int_0^1\operatorname{tr}(e^{rY}B e^{(1-r)Y}B)\,dr.
$$

In the eigenbasis of $e^Y$ the weights on $|B_{ij}|^2$ are $\int_0^1 w_i^r w_j^{1-r}\,dr$ for eigenvalues $w_i,w_j$. They are positive and at most $(w_i+w_j)/2$ by the arithmetic-geometric mean inequality. Hence
$0\le F''(z)\le\operatorname{tr}(e^Y B^2)\le h^2 F(z)$ with $h=\beta\kappa$. The first inequality gives $F(1)\ge F(0)$. For the other direction,
$F'(z)\cosh(hz)-h F(z)\sinh(hz)$ has nonpositive derivative and vanishes at zero. Thus $F(z)/\cosh(hz)$ decreases weakly on $[0,1]$ and $F(1)\le F(0)\cosh h$. These derivatives compare laws and use no physical time parameter.

**What if the added interaction mixes pointer positions?** A weaker bound survives even then. Define $\rho_s \propto e^{-\beta(H_0+sK)}$ at fixed $x,f,q$ and $p_s=\operatorname{tr}(\rho_s P)$ with $P$ the correct pointer projection. Here $s\in[0,1]$ indexes alternative laws. Differentiating the normalized exponential gives

$$
p'_s=-\beta\int_0^1\operatorname{tr}\left[\rho_s^r(P-p_s I)\rho_s^{1-r}K\right]\,dr .
$$

In the eigenbasis of $\rho_s$ the integrated form is a positive weighted inner product on Hermitian matrices. The same weight bound shows that the squared norm of any Hermitian $Y$ in this form is at most $\operatorname{tr}(\rho_sY^2)$. Applying the inner-product inequality gives $|p'_s|\le\beta\|K\|\sqrt{p_s(1-p_s)}$. Since $p_0=1/4$,

$$
\left|2\arcsin\sqrt{p_1}-\pi/3\right|\le\beta\|K\|.
$$

Faking the same success with unrestricted extra couplings to the pointer requires norm at least $0.36013$. The conclusion concerns one query in the Gibbs ensemble. Stability of a readout is no longer automatic.

### Why this cannot establish a past event

A stationary state need only commute with its law. Inside the alternative model one can select the ground projector of the **desired pointer sector** for each $x,f$ and normalize. These are ground states because the sectors are isospectral. This selection fakes perfect reports with no coupling. The normalized projector on the *whole* ground space was crucial. A different failure occurs if arbitrary extra interactions are permitted. At finite $\beta$, erase the off-diagonal dial blocks of the full state to get a positive definite $\rho_{\rm diag}$. The dial-diagonal law $-\log(\rho_{\rm diag})/\beta$ then reproduces every dial-diagonal observable, including all display statistics. It can contain forbidden contacts.

The conditional result is therefore about which hardware term is needed inside an audited model. Neither a flawless pointer nor the quantitative lower bound on that term certifies an event, an active choice, or a direction of time.

## 6. Can the observer change a perfect record by acting locally?

Treat a deterministic trace-preserving operation on a specified set of subsystems as a **test of access**. We ask whether it can map one perfect ground state into another at fixed tag and fault, with command changed by a nonzero difference $d$. We do not supply that operation in (1).

**Changing any action label requires access to at least five subsystems.** The command and display must both be accessible since their definite values change. A switch between identity and a nonidentity action also requires the dial since its state is pure for $b=0$ and maximally mixed for $b\ne0$. At least one spin in each pair must be accessible. The marginal of either entire pair is

$$
\tfrac12(F_q+F_{q\oplus b}),
$$

which changes whenever $b$ does. A deterministic operation confined to the complement preserves the marginal, since its adjoint fixes the identity. This necessity allows arbitrary local ancillas and discard.

Could four subsystems suffice between two nonidentity actions? The only remaining possibility is to touch command, display and one spin in each pair. On the untouched dial and two untouched spins the reduced state is

$$
\rho_b^{\rm untouched}=\frac18
\begin{pmatrix}I & \epsilon W_b\\ \epsilon W_b&I\end{pmatrix},
\qquad \epsilon\in\{-1,1\}.
$$

For untouched $A,B$ the off-diagonal block is $W_b/8$. Indeed $r_b$ with its ground-ray sign has coefficient matrix $W_b L$, so tracing out $ST$ gives $(L^\dagger W_b L)^{\mathsf T}/2$. Here $2L=P_q\otimes P_{q\oplus b}$ conjugates $W_b$ to itself since the two Pauli commutation signs agree. Reversing which spin is touched in a pair transposes the corresponding coefficient matrices, affecting only signs. Distinct labels have orthogonal $W_b$ under the trace inner product, so this marginal must change even when the dial alone is maximally mixed for both labels. This excludes four subsystems.

The limit has a quantitative version. If an entire pair is inaccessible, the output has overlap probability at most $1/2$ with the desired ground ray when switching between identity and nonidentity. For a switch between distinct nonidentity actions the ceiling is $1/4$. Indeed for a pure initial pair marginal the output is supported on $F_q$, and the desired ray has only half its weight there. For a pure target marginal the output puts only half its weight there. For two distinct nonidentity labels the support of the unchanged marginal projects the target ray down to its $F_q$ component of squared norm $1/2$. The output has weight $1/2$ in this component's pair sector, giving the product bound $1/4$. If the new command and display are both definite and correct, (4) has gap $3$ above its unique zero in that sector at the example coefficients. The corresponding output mean energies are then at least $3/2$ and $9/4$.

**Five subsystems suffice for a reversible ground-space map.** For $a=(u,v)$ put $\sigma_a=(-1)^{uv}$. Direct multiplication gives $W_b l_b=\sigma_b r_b$. Define one unitary by its action on each command and display block. It shifts $(x,a)$ to $(x\oplus d,a\oplus d)$ and its spin and dial block is

$$
\Pi_L P_d^{T} + \sigma_{a\oplus d}\sigma_a\,\Pi_R P_d^{S}.
$$

The superscripts indicate which spin carries $P_d$. On the ground space $a=b$. In either dial configuration the shifted Bell label is $q\oplus b$, so multiplying by $P_d$ introduces the same sign on both components. The relative sign changes from $\sigma_b$ to $\sigma_{b\oplus d}$ as required. Thus the map acts on precisely the command, display, dial, $S$ and $T$. It needs no access to either reference, the fault, or the tag. The proof covers all four labels even when the fault is unknown.

This unitary relates allowed states. It is **not generated by (1)**, whose command and display commute with the law. The existence of the map gives no physical account of what could initiate it. Restricting control to the observer's command and memory rules it out, even though both readings are internal.

## 7. Can a fixed law force a coherent choice and keep the independent test?

**For a perfect independent display, there is an obstruction.** If no energy term touches both the action label registers and the pointer, a coherent superposition of distinct correct reports and the corresponding mixture have the same mean energy. Cross terms vanish on tracing out either side. Thus if the superposition is a ground state, the mixture and each branch in it are also ground states. Energy minimization cannot force that coherence. This holds even for entangled, correlated branches with extra spectator systems.

A quantitative version allows errors and arbitrary finite dimensions. Let $A$ denote a pointer sign and $B$ the corresponding sign of the actual label, for example a bit of $x\oplus f$. Here $A,B$ denote observables, not the earlier reference qubits. They act on disjoint subsystems, square to identity and are Hermitian. Let $H'$ have a unique ground ray, gap $\Delta$ to the next level, and total energy span $L$. Suppose $H'=H_{\rm blind}+J$, with each term of $H_{\rm blind}$ commuting with $A$ or $B$ and $\|J\|\le\delta$. In the ground state let $\epsilon=\Pr[A\ne B]$. Then

$$
\boxed{\displaystyle
\Delta\big(\operatorname{Var} A+\operatorname{Var} B\big)
\ \le\ 4L\epsilon(1-\epsilon)+4\delta .}
\tag{7}
$$

Indeed, subtract the ground energy and put $E_U=\langle U^\dagger H'U\rangle$ in that ray. For every blind term the contributions to $E_A+E_B-E_{AB}-E_I$ cancel, since conjugation by at least one sign leaves that term invariant. The contribution of $J$ is at most $4\delta$. Also $E_I=0$, $E_A\ge\Delta(1-\langle A\rangle^2)$ and likewise for $B$. Finally $E_{AB}\le L(1-\langle AB\rangle^2)=4L\epsilon(1-\epsilon)$. These bounds follow by projecting the comparison vectors onto the ground ray and its orthogonal complement. No physical application of a sign flip is needed.

A balanced, perfectly reported binary alternative in a unique ground state therefore requires $\delta\ge\Delta/2$. At $\delta=0$ with both signs balanced the ratio $\Delta/L$ can be at most $2\epsilon(1-\epsilon)$. Degenerate ground spaces evade this latter constraint, as in (1). This derivation also applies within an invariant sector preserved by both signs, using the gap and span there.

### Sharpness and the price of coherence

The reversible operator of Section 6, denoted $U_d$, squares to $\sigma_d I$ on the entire Hilbert space. Choose $T_d=U_d$ for $\sigma_d=1$ and $T_d=iU_d$ otherwise. This is a Hermitian involution. The fixed law

$$
H'=H+\frac{\alpha}{2}(I-T_d),\qquad 0<\alpha\le1,
$$

has a coherent ground ray in each sector of fixed $q,f$ and a two-element command orbit $\{x,x\oplus d\}$. The original ground space there consists of two perfect rays, exchanged up to phase by $T_d$. Their equal-weight combination with eigenvalue $+1$ has zero energy. The orthogonal combination costs $\alpha$. The complementary subspace is invariant, since $T_d$ preserves the original ground space and is Hermitian. There $H\ge I$ by (4) at the example coefficients, and the added term is positive. Hence the new gap is exactly $\alpha$. For a sign of a bit changed by $d$, agreement is perfect and both signs are balanced. Taking $J=-\alpha T_d/2$ saturates (7).

This construction uses a direct interaction involving both command and display and forfeits independent verification. Their separate sign readings no longer commute with the law. The extension permits a coherent choice relation at the expense of a stable independent pointer.

**Interaction size differs from access size.** Although the full shift touches five subsystems, its expression in Section 6 is a sum of two four-body terms. In the natural register partition this is minimal for an operator preserving the entire original ground space and mixing omission with an active alternative. To see this, take a matrix element from a definite command and display with $b=0$ to fixed changed values with $b'=d\ne0$, keeping $q,f$ fixed. Any term supported on at most three subsystems must spend two of them changing command and display. The remaining one can change the dial or the spins, never both. Acting on the identity-link ground state, a product of the symmetric dial vector and the spin vector $|q\rangle\!\rangle|q\rangle\!\rangle$, the sum of all these terms has zero projection onto the antisymmetric dial vector times the spin subspace orthogonal to that original spin vector. The desired active ground ray has squared projection $1/2$ there. Since ground-space preservation requires a multiple of that ray in the target block, the multiple must vanish. This argument allows cancellations among the terms and gives no obstruction to approximate mixing through excited states.

## Checks and limits

[Receipt.lean](Receipt.lean) proves the square full-rank matrix identification criterion and trace overlap, the real inner-product projection algebra used in (3), the scalar bounds and inverse certificate, the block determinant identity, a weighted risk bound, the thermal polynomial identities and score, the matrix symmetry argument for a polynomial state with transitive pointer shifts, the ratio bound for four sectors, and the operator cancellation and inequality in (7) given the spectral and norm estimates. Complex spaces can be regarded as real ones for the compression estimate. The construction of the physical projections, spectral reduction, equality examples, construction of the physical shift operators, matrix exponential inequalities, access bounds, and the sharpness and minimality arguments for (7) are hand proofs here.

[check.py](check.py) uses integer matrices and rational arithmetic to verify all Bell-label shifts, 448 trace-overlap cases including every permutation of the two-carrier computational basis, and all 128 levels for each of 64 command, fault and calibration-offset combinations at the stated coefficients. It also tests all 64 combinations of tag, active label and shift in the ground-space map and all four choices of untouched spin pairs. It independently sums the weights and checks both scores. These finite tests do not establish the arbitrary-unitary or arbitrary-Hamiltonian theorems.
