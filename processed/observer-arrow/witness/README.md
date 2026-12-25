# A writable command and an independent witness on an undirected chain

**One fixed law can link a command to an unsampled target change and a separately verifiable record.** It can also make that record arbitrarily reliable. There is a price. In this example the best local attempt to change the command and pass the opposite stationary test succeeds with exactly twice the fault-report error probability.

At a 4:1 ratio of the two couplings, the independent fault test scores **96.89%**, an unread memory test leaves the lowest-energy space with probability **3.11%**, and even giving the controller all three observer spins yields at most **6.23%** success in switching to the other solution. The last two bounds are attained. No clock reading or sample selection enters these numbers.

There are two senses of choice here. The physical command is mixed by the interaction. Its extremal signs label stationary alternatives with different target marginals. A local operation can have an exactly calculable component in the other solution. **Nothing here supplies an occasion for that operation.** The global comparison works equally well backwards. There is no temporal order in the law, and no proof that either solution is earlier.

## 1. The five-spin test

Write $X,Y,Z$ for the Pauli (/ˈpaʊli/) matrices. In spatial order the five qubits are the observer's memory $M$, a relay, its command $C$, the target $S$ and an independent witness $W$. Only the target touches the witness. For $J,k>0$ take

$$
H_f=-\sum_{i=1}^4(J_i Z_iZ_{i+1}+k X_iX_{i+1}),\qquad
(J_1,J_2,J_3,J_4)=J(1,1,f,1).
$$

The sign $f=\pm1$ is the actuator polarity. One can include it in a single law as an inaccessible internal register, replacing $f$ with its sign operator. This makes the third link term involve three factors. A missing-bond alternative deletes **both** interactions between sites 3 and 4. No term prescribes a correct answer, a direction, a ready pointer, a time parameter, or an initial spin state.

Every physical spin is writable in the limited sense that no nontrivial observable on it alone commutes with $H_f$. To commute, its commutators with $X$ and $Z$ would have to vanish separately by the independent operators on a neighboring site. The global signs $Q=\prod_i Z_i$ and $F=\prod_i X_i$ commute with $H_f$ and anticommute with each other. Thus all energies are paired. These are genuine global resources and allow a simple counterinterpretation as correlated sectors.

Set

$$
D=\sqrt{J^4+J^2k^2+k^4},\quad E=\sqrt{2(J^2+k^2+D)},\quad
T=J^2/D,\quad U=JE/(2D),\quad V=J(D+J^2)/(DE).
$$

At fixed $f$ the lowest energy is $-2E$ and the ground projector $P$ has rank two. For **all** states supported on $P$, write $q=\langle Q\rangle$. The following are full-state expectations.

| Observable | Mean |
|---|---:|
| Memory $Z_M$ | $Tq$ |
| Command $Z_C$ | $U^2 q$ |
| Target $Z_S$ | $fTUq$ |
| Witness $Z_W$ | $fTq$ |
| Command times target | $fV$ |
| Memory times witness | $fT^2$ |

The two rays $\psi_\pm$ may be defined **using the command alone** by maximizing and minimizing $\langle Z_C\rangle$ in the stationary ground space. These extrema are unique rays because $PZ_C P=U^2 QP$ and each $Q$ sign occurs once. The difference in target-positive probability between them has magnitude $TU$. The target has genuinely different reduced states even when no other system is read. Reversing the actuator polarity flips the target and witness without changing the observer marginal, since $X_4X_5$ relates the two laws and preserves $Q$. Under a fair prior on $f$, the observer side alone cannot learn the polarity from matched stationary states.

Comparing the two separate endpoints estimates $f$ with error

$$
e=\Pr[Z_M Z_W\ne f]=(1-T^2)/2 .
$$

This holds for arbitrary populations and superpositions of the commands. There is no direct witness wire to the command, polarity register or memory. At the missing bond the right pair has a unique ground vector with $Z_4Z_5=X_4X_5=1$, a Bell pair. Both right signs then have zero mean for *every* ground state, regardless of the left ground degeneracy or selection. The contrast and fault advantage disappear. This conclusion assumes the isolated right-pair law is kept fixed. Section 5 removes that calibration in a different, full-state test.

Unread sharp measurement of either $Z_M$ or $Z_W$ has failure probability $e$ for the ground-space test. Indeed each sign compresses to $\pm T Q$ there. The unread measurement averages identity with conjugation by that sign, and the latter leaves only weight $T^2$ in the space. A high-fidelity pointer here has a small but strictly positive disturbance. This test does not describe a mechanism which physically performs the measurement.

## 2. Derivation and excited-state check

Define two commuting two-qubit operator algebras using the following table. Each row gives generators of ordinary effective spins $u,v$. Their squares and commutation signs follow by multiplying Pauli matrices.

| Copy | $z_u$ | $z_v$ | $x_u x_v$ | $x_v$ |
|---|---|---|---|---|
| First | $Z_1 Z_2$ | $fZ_3 Z_4$ | $X_2 X_3$ | $X_4 X_5$ |
| Second | $Z_4 Z_5$ | $Z_2 Z_3$ | $X_3 X_4$ | $X_1 X_2$ |

Together with $Q,F$ this gives five commuting spin *factors*, with anticommuting generators in each factor. For example the four effective $z$ signs and $Q$ distinguish every physical basis word, and the five complementary $x$ generators flip them independently. The negative of $H_f$ is the sum of two copies of

$$
h=J(z_u+z_v)+k(x_u x_v+x_v),\qquad
h^2=2(J^2+k^2)I+2\Lambda,\qquad
\Lambda=J^2 z_u z_v+k^2x_u+Jk z_u x_v .
$$

The three terms in $\Lambda$ anticommute, so $\Lambda^2=D^2 I$. For $\sigma,\delta\in\{-1,1\}$ define $E_\sigma=\sqrt{2(J^2+k^2+\sigma D)}$. The rank-one spectral projectors of $h$ are

$$
\frac14(I+\sigma\Lambda/D)(I+\delta h/E_\sigma).
$$

These are projections by the squared identity, with trace one by Pauli orthogonality. Their three relevant expectations are

$$
\langle z_u z_v\rangle=\sigma T,\quad
\langle z_u\rangle=\frac{\delta J}{E_\sigma}
     \left(1+\frac{\sigma(J^2+k^2)}D\right),\quad
\langle z_v\rangle=\frac{\delta J}{E_\sigma}
     \left(1+\frac{\sigma J^2}D\right).
$$

Both copies take $(\sigma,\delta)=(+,+)$ in the ground space, giving $T,U,V$. Multiplication gives $Z_M Q=(z_u z_v)_2$, $Z_C Q=(z_u)_1(z_u)_2$, $Z_S Q=f(z_u z_v)_1(z_u)_2$ and $Z_W Q=f(z_u z_v)_1$. This proves the table. The ground gap at fixed polarity is $E_+-E_->0$. A product eigenstate with opposite $\sigma$ signs in the two copies instead has $\langle Z_M Z_W\rangle=-fT^2$. **The simple endpoint fault test can give the wrong polarity with high confidence on excited states.** A ground or ensemble assumption really matters.

### Full-rank alternative

For inverse temperature $\beta>0$ use the stationary state proportional to $e^{-\beta H_f}(I+\eta Q)$ with $|\eta|<1$. Every reduced density matrix has full support. The bias $\eta$ selects populations of the conserved charge. No field or dynamics for producing it is deduced. The same table holds with $q=\eta$ and $U,V,T$ replaced by the one-copy averages of the displayed expectations, weighted by $e^{\beta\delta E_\sigma}$. In particular

$$
T_\beta=T\frac{\cosh(\beta E_+)-\cosh(\beta E_-)}
                   {\cosh(\beta E_+)+\cosh(\beta E_-)}>0 .
$$

The one-copy $U_\beta$ is positive too. In its numerator the $+$ contribution is proportional to $(1+(J^2+k^2)/D)\sinh(\beta E_+)/E_+$ and exceeds the magnitude of the $-$ contribution since $\sinh(\beta x)/x$ is strictly increasing for $x>0$. Thus even full-rank stationary alternatives with opposite bias have different target marginals. At $\eta=0$ each individual sign is fair, and the product of memory and witness still estimates $f$ above chance. This is a property of a specified ensemble, with no claim of thermalization.

## 3. Exact local switching theorem at every energy

Now allow any odd length $n\ge3$, arbitrary nonzero real $J_i$ and positive $k_i$ in place of $k$. The following proof uses no energy selection. The mechanism is an exact pair of anticommuting conserved operators. For related work on strong zero modes in spin chains see [Fendley (2016)](https://arxiv.org/abs/1512.03441). No novelty claim is made for the zero modes.

For odd $j$ set

$$
R_j=Z_j\prod_{i>j}Y_i,\qquad L_j=\left(\prod_{i<j}Y_i\right)X_j,\qquad
c_{j-2}=-\frac{k_{j-1}}{J_{j-2}}c_j\quad(j\ge3),\qquad
\sum_{j\ {\rm odd}}c_j^2=1,\quad c_n>0 .
$$

Let $R=\sum c_jR_j$, $L=\sum c_jL_j$, $G=-i\prod_i Y_i$. Strings within each family anticommute in distinct positions. $G$ anticommutes with $R$, $G^2=-I$ and $L_j=G R_j$. Thus $R,L$ are Hermitian signs and $RL=-LR$. They both commute with $H$. To see the cancellation directly, $[H,R_j]$ has only the terms $2i k_{j-1} X_{j-1}Y_j\cdots Y_n$ and $2i J_j X_{j+1}Y_{j+2}\cdots Y_n$, omitting absent bonds. Consecutive odd strings cancel by the recurrence. $G$ commutes with $H$ term by term.

Choose any physical cut after site $m$, $1\le m<n$. Define

$$
w=\sum_{j\le m} c_j^2,\quad a=\sqrt w,\quad b=\sqrt{1-w},
\quad A=\sum_{j\le m} c_j R_j/a,\quad B=\sum_{j>m} c_j R_j/b .
$$

Then $R=aA+bB$, where $A$ and $B$ are anticommuting Hermitian signs. $A$ extends across the cut, $B$ lives entirely on the suffix, and $U_m=GA=\sum_{j\le m} c_j L_j/a$ lives entirely on the prefix. Write $P_\pm=(I\pm R)/2$.

**Theorem.** For any state supported on $P_+$, any deterministic channel confined to the prefix produces probability at most $w$ of passing $P_-$. The unitary $U_m$ attains it. For every input vector $\psi$ in $P_+$,

$$
P_- U_m\psi = a L\psi .
$$

Thus the entire successful component is the prescribed partner in exactly the same energy sector if $\psi$ had definite energy. The theorem also holds with signs exchanged. The operation is an access test, not part of $H$.

**Proof.** Anticommutation gives $P_\pm A P_\pm=\pm aP_\pm$ and $P_\pm B P_\pm=\pm bP_\pm$. The suffix mean $b$ is unchanged under any allowed channel. In every output state $\langle A\rangle^2+\langle B\rangle^2\le1$, because every real combination of the two signs squares to its squared coefficient norm times identity. Consequently $\langle A\rangle\ge-a$ and $(1-\langle R\rangle)/2\le w$. The claimed identity follows from $P_-G=GP_+$ and the compression of $A$. No rank, independence of witness errors, or gap hypothesis enters.

**Optimal witness.** The suffix sign $B$ has binary guessing advantage $b$ on equal prior signs, where advantage means twice the accuracy minus one. The compression makes this result uniform over all sign states. Against a matched pair $\psi,L\psi$ it is optimal. Acting only on the prefix, $U_m$ can replace the second state by $U_m L\psi=A\psi$ without changing a suffix test. The latter has overlap $a$ with $\psi$. For any Hermitian contraction $T'$ the difference of its two expectations is bounded by $\|\psi+A\psi\|\|\psi-A\psi\|=2b$ using the real inner product. This argument includes arbitrary suffix measurements and matched mixed pairs by linearity. At a fixed degenerate energy two *unmatched* states could carry other distinguishing information. The equality is minimax there, with the matched pair furnishing the upper bound.

An unread sharp measurement of $B$ leaves the full original **sign** sector with probability $w/2$ by compression. If one also requires the original energy, further failure may occur. In the five-spin ground doublet for $m=3$, $B=Z_W$, $R=fQ$ on the ground space and no extra failure occurs. The last identity follows from $PZ_WP=fTQP$, $\{R,Z_W\}=2T I$ and $[R,H]=0$. Within the two-dimensional ground space $R$ is diagonal in $Q$ since every $R_j$ commutes with $Q$ for odd $n,j$.

For this five-spin cut,

$$
w=\frac{k^2(J^2+k^2)}{D^2}=1-T^2,\qquad
U_3=\pm X_1X_2X_3\frac{J Z_1Z_2+k X_2X_3}{\sqrt{J^2+k^2}} .
$$

The irrelevant overall sign depends on $f$. This proves the three-way equality for the physical system in Section 1,

$$
\boxed{\Pr_{\max}(\text{opposite stationary ray})=2\,\Pr(\text{wrong polarity estimate})
=2\,\Pr(\text{failure under unread memory test}).}
$$

The operator $U_3$ touches only the observer. It also **flips its memory**, since it anticommutes with $Z_M$. It has no direct access to either the target or the witness. The unconstrained target marginal cannot change under that local channel. The successful component is defined by a global stationary test and is not a deterministically created new state. This is exactly where an assumed application followed by an assumed selection would sneak in a causal story.

For a uniform chain of length $2N+1$ put $r=k/J$. Then $c_{2j+1}^2=r^{2(N-j)}/\sum_{\ell=0}^N r^{2\ell}$. At $r<1$, a fixed short prefix loses switching power exponentially as the right end recedes. At $r=1$ each odd site has equal weight. At $r>1$ the permission to switch concentrates near the left end. These are spatial profiles of a conserved degree of freedom. Reflection or a relabeling of the spin axes can reverse the picture.

## 4. Weak measurements, feedback and the exact disturbance cost

Grant the suffix a general measurement, including local feedback depending on its outcome. The following optimum is for the **uniform full-spectrum sign ensembles** $(I\pm R)/2^n$, and therefore a lower bound on worst-case disturbance if a discrimination guarantee must hold at all energies. For a fixed specified energy alone the lower bound need not follow from this trace argument.

For requested binary advantage $0\le d\le b$, the least mean probability of leaving the original sign sector is

$$
\boxed{\frac{w}{2}\left(1-\sqrt{1-d^2/b^2}\right).}
$$

**Proof.** Let $\tau$ denote normalized trace on the relevant space. Write $A=A_0\otimes V$ with $V$ the product of all suffix $Y$ signs, $\tau(A_0)=0$ and $\{V,B\}=0$. Let the suffix channel $\Phi$ have operation matrices $K_i$ including every feedback step, with $\sum_i K_i^\dagger K_i=I$ and guessed signs $u_i$. Its adjoint acts on observables. Mean sign retention minus mean failure is

$$
\tau(R\Phi^\dagger(R))=
w\tau(V\Phi^\dagger(V))+(1-w)\tau(B\Phi^\dagger(B)).
$$

The second trace is at most one. For $P_\pm^B=(I\pm B)/2$ put $p_i^\pm=2\tau(P_\pm^B K_i^\dagger K_i)$. These are two probability laws and $d=(b/2)\sum_i u_i(p_i^+-p_i^-)$. The first trace is at most $\sum_i\sqrt{p_i^+p_i^-}$. Indeed split each trace of $V K_i^\dagger V K_i$ by $P_\pm^B$ and use the matrix Cauchy–Schwarz (/ˈkoʊʃi ʃwɔrts/) inequality on $K_i V P_\pm^B$ and $V K_i P_\pm^B$. Each term is bounded by $\sqrt{p_i^+p_i^-}/2$. Factoring each $p_i^+-p_i^-$ into the sum and difference of square roots gives

$$
(d/b)^2+\left(\sum_i\sqrt{p_i^+p_i^-}\right)^2\le1 .
$$

This proves the bound. For equality take the two positive square roots $K_\pm=\sqrt{(I\pm (d/b)B)/2}$. The channel fixes $B$ and attenuates $A$ by $\sqrt{1-d^2/b^2}$. Both the gain and sign-sector cost attain the stated values on every individual sign state. This optimization grants all instruments as a mathematical test. It does not derive the manufacture of a physical record of their outcomes without spare capacity.

## 5. Can an unrelated disconnected law share the state?

There is a stronger way to verify the interaction than reading the witness bit. Suppose the full observed density matrix is $\rho_\beta\propto e^{-\beta H}$ with $\beta>0$ at fixed polarity and equal charge weights. If the cut bond has $|J_m|\ne k_m$, **no nonscalar disconnected Hermitian operator $K_L\otimes I+I\otimes K_R$ can even have this state as a stationary state**, allowing arbitrary many-body terms on either side. No ensemble or temperature assumption on the competitor is needed. The input to the test is the complete density matrix, not one sample. The same argument works for any injective real spectral weight on $H$.

Indeed $[\rho_\beta,K]=0$ implies $[H,K]=0$ by injectivity of the exponential on the real energy spectrum. Taking partial traces of the latter shows that the two internal commutators vanish individually. The cut commutator must then vanish on its own. Expand both $K_L,K_R$ into Pauli words. Any term involving a nonidentity interior factor must have its endpoint coefficient commute with both $Z$ and $X$, since its commutator cannot be canceled by the opposite side. Thus it acts as identity on that endpoint. For terms acting only at the endpoints the coefficients of $X$ and $Z$ must vanish by their distinct $Y$ contributions. The two $Y$ coefficients $x,y$ must satisfy $J_m x=k_m y$ and $J_m y=k_m x$. These imply both zero. Each $K$ therefore avoids the boundary site. Recursively taking the commutator at the next edge inward, now with one endpoint absent, forces identity there too, until only scalar terms remain. At $J_i=k_i$ throughout, the sum of all $Y$ signs commutes with $H$, an explicit exception.

A quantitative version uses the norm $\|A\|_2^2=\tau(A^\dagger A)$. Let $\mu$ be the minimum of all $|J_i|,k_i$ and $\big||J_m|-k_m\big|$, $r=\max(m,n-m)$ and $K$ disconnected and traceless. Then

$$
\|[\rho_\beta,K]\|_2\ \ge\
\beta\lambda_{\min}(\rho_\beta)\,
\frac{2\mu}{\sum_{i=0}^{r-1}(1+\|H\|/\mu)^i}\,\|K\|_2 .
$$

To see this, first estimate the commutator with $H$. In the normalized trace inner product the cut commutator is orthogonal to the internal terms. On boundary-containing words its smallest singular value is at least $2\mu$ by the expansion above. For the only overlapping outputs use $(Jx-ky)^2+(Jy-kx)^2\ge(|J|-k)^2(x^2+y^2)$, reversing the sign of $y$ for negative $J$. Delete those words. The commutator norm of the remainder grows by a factor at most $1+\|H\|/\mu$ by the triangle inequality. The next pair of exposed edges now has nonidentity factors on the deleted sites, so these commutators again separate orthogonally. Sum the geometric bound on all removed parts. Finally in the energy basis the absolute divided differences of the normalized exponential are at least $\beta\lambda_{\min}(\rho_\beta)$. The estimate can be very small and does not guarantee a feasible tomography experiment.

## 6. What survives and what fails

The model avoids clock postselection, blank memory and a direct command–witness term. Its witnesses are genuinely coupled to the rest of the system. A physical difference between the extremal command alternatives and the disconnected-law obstruction survive. But the alternatives are related by an exact symmetry, and the global conserved charge can account for all of the command bias. A stationary state can realize either sign, both in a mixture, or their coherent combination. No part of this proves an act of initiating a choice. In particular the optimal truncated switch is an allowed **comparison** only. A successful projective test on the opposite sector would itself be an additional physical assumption.

[Wire.lean](Wire.lean) proves the normalized string algebra, paired-ray component, control bound, finite cancellation and the real inner-product distinguishability bound. [Witness.lean](Witness.lean) proves the probability-law fidelity inequality, scalar weak-measurement cost, exact control formulas and the anisotropic boundary obstruction algebra. [check.py](check.py) uses exact Pauli arithmetic on 180 cuts of lengths 3 through 19, checks both spectral signs and all projector coefficients used in 32 five-spin examples, and verifies the dimension of the disconnected commutator kernel off and at isotropy in two examples. The physical reduction to the string relations, spectral decomposition, finite-rank channel and operator-norm arguments, and asymptotics are written proofs. No independent review, claim of priority or test on experimental data is implied.
