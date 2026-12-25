# Which observations can reveal a collapse of geometry?

The clock and its conjugate quantity lead to different answers. Losing coherence between clock readings preserves every correlation that can be measured separately at each reading. In the proposed reduction it also changes the gravitational gain distribution. I construct an interior dilaton observable sensitive to that change in a finite matter truncation. Holding the gain exactly fixed forbids that change in the first place.

## 1. Keep the input assumptions visible

Start with the null-ray construction in [Chandrasekaran, equations (2.3)–(2.13)](https://arxiv.org/pdf/2611.34924#page=7) and the [separate proposed clock reduction](../../jt-clock-review/README.md). These are different inputs. In particular, the cited paper gives a wavefunction over positive clock readings at fixed corner charges. Fixing the dilaton gain as an additional constraint is a hypothesis to be tested.

Use the smooth zero-tip-regulator limit, affine fraction $q=u/u_*$, fixed curvature length $L$, and the corner frame of the review. Set $s=\log(u_*/L)$. Include the observer in matter $\mathcal M$. Rescale the wavefunction by $\sqrt{Le^s}$ in changing measure from $du_*$ to $ds$. On the unbounded clock the fractional representation is
$$
\mathcal H=L^2(\mathbb R,ds;\mathcal M),\quad S\psi(s)=s\psi(s),\quad
G=i\hbar\partial_s,\quad
G=C_R+C_L-2\Phi_0 ,
$$
where $C_R,C_L$ are the corner dilatons and $\Phi_0$ the common tip value. The derivative represents the **negative** canonical log momentum. The last equality is the proposed geometric identification, with the symmetric ordering in the original measure. The differential operator has its usual square-integrable first-derivative domain. Neither its parameter nor the null coordinate will be called elapsed time.

In the affine representation, when the boost is unitarily implemented, the change of coordinates is $W\psi(s)=U_s\psi(s)$, $U_s=e^{isK/\hbar}$. Then $WGW^\dagger=i\hbar\partial_s+K$ on the transported domain. A reading-dependent representation of the observer's matter operator $B$ is $U_sBU_s^\dagger$. Transform both states and tests, and all probabilities agree. A detector fixed in one frame and redefined as constant in the other would be a different detector. The fractional results below can be formulated without assuming a global boost representation of the full scalar field.

We analyze three logically separate theories.

- **One gain sector.** Solve $G=g$ in the generalized sense. In fractional variables physical sections have coefficient $e^{-igs/\hbar}\psi$ with physical inner product on $\mathcal M$. Their norm on the entire real line would be infinite. The affine version is $e^{i(K-g)s/\hbar}\psi$.
- **Normalizable packets.** Use the full unbounded clock, allowing a distribution of gains. The possible collapse law may change this distribution. A superselection rule prohibiting *measurements of phases between gains* still allows measuring differences in their weights.
- **Capped readings.** The clock wavefunctions have $s\le s_{\max}$. Projection onto this subspace respects the coordinate tests below. Translation of every sharp reading by arbitrary real amounts is impossible on this spectrum. One cannot carry the self-adjoint generator of those translations over unchanged. Our interior gain discriminator is proved for the unbounded representation. A boundary completion would need a separate analysis.

No freely propagating signal, time of an intervention, collapse rate, pure detector or chosen earlier section has been added. The spacetime model already contains a null cone, a tip, a choice of matter algebra and boundary data. These tests cannot derive spacetime from a structureless set.

## 2. A complete blindness test for clock-diagonal observations

The coherent candidate is an arbitrary normal joint state $\rho$. The other candidate is a nonselective measurement of $S$ only,
$$
\mathcal D(\rho)=\sum_\alpha m_\alpha(S)\rho\,m_\alpha(S)^\dagger,\qquad
\sum_\alpha |m_\alpha(s)|^2=1 .
$$
This covers bins of any width and smooth responses, with an integral replacing a sum if required. The outcome label is not handed to an external register. A physical log-reading record in the observer is an additional correlation that must be included explicitly. There is no normal density matrix obtained by simply deleting all off-diagonal entries in the exact continuous position basis.

**Theorem.** Every bounded effect acting pointwise as $E(s)$ on matter, including the entire observer, has exactly the same expectation in both candidates. Indeed $\sum m_\alpha^\dagger E m_\alpha=E$ since the factors are scalar at each reading. This includes entangled and arbitrarily old records, conditional matter statistics on any set of readings with nonzero probability, and joint comparisons of as many simultaneous observers as desired. Any controlled basis change, instrument or contact acting within the same blocks commutes through the clock mask. For a measurement of bins, the result extends to arbitrary operations coherent *within* a bin. In particular an observer who already has a perfectly readable copy of a bin cannot distinguish the alternatives by looking at the copy.

**Converse for projective bins.** If $P_j$ are the bin projectors, blindness for all states is equivalent to $E=\sum_jP_jEP_j$, precisely block diagonality by bin. If two blocks have a nonzero matrix element, a superposition of vectors in those blocks with a suitably chosen phase witnesses the difference. For a finite general mask $d_{ij}=\sum_\alpha m_\alpha(i)\overline{m_\alpha(j)}$, the fixed effects have zero entries wherever $d_{ij}\ne1$. [Blind.lean](Blind.lean) checks the pairing, fixed-point test and arbitrary controlled changes of basis.

**Converse for Gaussian loss on a continuous clock.** Take $D_k=e^{-ikS/\hbar}$ and the mixture of their conjugations with a centered Gaussian of nonzero variance. If $\mathcal D^*(E)=E$, iteration as an algebraic identity gives invariance under averaging against Gaussians of variance $n$ times as large. For any fixed $h$, the norm of $D_h^\dagger E D_h-E$ is bounded by $\|E\|$ times the integral absolute difference between those broadened densities and their translates by $h$. By rescaling this tends to zero. Thus $E$ commutes with every $D_h$, hence with the spectral projections of $S$ and acts pointwise in its multiplicity representation. No physical repetition is assumed. An isolated pair of kicks can have periodic fixed effects, so this stronger converse is not asserted for every mask.

## 3. Why an exact sector and a literal clock projection conflict

A multiplication operator $m(S)$ takes a section $e^{-igs/\hbar}\psi$ back to that same fiber only if $m$ is constant almost everywhere on its support. Equivalently $i\hbar\partial_s m=0$ distributionally. In a mixture, components outside a protected space cannot cancel by adding positive operators. For generalized sections one can instead use the Fourier description below. There is no projection onto a singleton of nonzero probability in the continuous kinematic spectrum. A bare clock pinching followed by declaring the state a solution again is not a physical measurement rule.

The same obstruction persists for a joint operation $B(s)$ on matter and the clock acting pointwise. To preserve the fiber on all inputs it must act constantly in the fractional representation, since $B(s)\psi$ must be independent of $s$ for each $\psi$. In affine variables it can look quite nonconstant. This allows measuring a **relative matter observable** without licensing an absolute clock projection.

For any probability law $\mu$ of kicks, define $\mathcal D_\mu(\rho)=\int D_k\rho D_k^\dagger\,d\mu(k)$. It multiplies the clock kernel by the characteristic function of the kick law at $(s-t)/\hbar$ with the minus sign. The operator identity $D_k^\dagger G D_k=G+k$ gives gain law $P_G*\mu$. In a single ideal sector the gain distribution would become $g+\mu$. Under a requirement of the same exact gain the only admissible law is the trivial one. In packets, only a trivial kick law preserves even one normalizable gain distribution exactly. See [the gain study](../gain/README.md) for quantitative cost and sharp examples.

A gain-dependent apparatus can conserve $G$ as an observable and still measure its value. In the affine frame, such a test generally compares amplitudes at distinct readings. It lies outside the blindness theorem. A measurement of $G$ is a different collapse hypothesis from a measurement of $S$.

## 4. Reading the response from inside one ray

Why should an interior device have any access to gain? The dilaton constraint gives a concrete candidate. Take a right ray with matter flux $T(q)$ in the chosen units. The Dirichlet solution is
$$
\Phi(q)=(1-q)\Phi_0+q C_R+\int_0^1 [\min(q,x)-qx]\,T(x)\,dx .
$$
It satisfies $\Phi''=-T$ and both boundary values. A change of $G$ by $k$ at fixed corner charges and fractional matter changes the tip by $-k/2$. The difference solves the homogeneous equation. Therefore
$$
\Phi_k(q)-\Phi(q)=-(1-q)k/2,\qquad
F=4[\Phi(3/4)-\Phi(1/4)],\quad F_k=F+k .
$$
The result uses two interior locations and does not require either endpoint value as a detector input. Each point evaluation can be replaced by a smooth normalized average with that same centroid. The response is unchanged. The two locations are labeled relative to geometry, so this grants an extended, relationally anchored apparatus. No message from the tip or from outside the diamond is posited.

More explicitly,
$$
F=G+(C_R-C_L)+N,\qquad N=\int_0^1 W(x)T(x)\,dx,\qquad
W(x)=4[\min(3/4,x)-\min(1/4,x)-x/2].
$$
For $x<1/4$, $W(x)=-2x$. With smoothed samples this remains exact to the left of their supports. Unequal corner charges give a constant offset. Unknown matter fluctuations add noise. They need not be independent of the clock. [Interior.lean](Interior.lean) checks the differential uniqueness step for smooth extensions with the same source, the response and the left weight.

**Quantum status.** In a truncation where the stress integral is a self-adjoint matter operator $N$ independent of $s$, the commuting tensor factors define $F$ by the spectral theorem. $D_k^\dagger F D_k=F+k$ follows exactly on the transported domain, or directly for bounded functions of $F$. The [four-mode construction](../record/README.md) supplies this case. It does not require an ideal external gain meter. In the unregulated quantum field theory the existence of this smeared dilaton as an observable of the accessible algebra is **not proved**. In particular the source kernel reaches to the ends, and extending it by zero can leave jumps in its derivative. Smearing the two samples does not by itself remove all endpoint singularities. A model that grants only local scalar currents, or only observables diagonal in $S$, cannot adopt this extra access for free.

## 5. Consequences that survive calibration errors

Whenever this $F$ exists, its law changes from $P$ to $P*\mu$ for any joint source, including a source entangled with the detector. No nontrivial $\mu$ leaves $P$ exactly fixed. Indeed the characteristic function of $P$ is continuous and nonzero in some neighborhood of zero. Equality would force the characteristic function of $\mu$ to be one there, implying a zero kick almost surely. This is a statement for **each given pair**. It supplies neither a uniformly powerful test against unknown states nor a guarantee that an observer can keep the answer. Both require more information, quantified in [the detector calculation](../record/README.md).

An independent additive measurement error with the same law under both hypotheses simply replaces $P$ by its convolution with that error law. Exact inequality of the distributions still holds. Their statistical distance can be arbitrarily small. For an arbitrary state error of trace distance at most $\epsilon$ under either hypothesis, any specified one-shot success probability changes by at most $\epsilon$.

A change of the readout convention cannot settle which collapse is being tested. In a frame where the final record is a bare material bit, the hypothesized dephasing must be transformed along with the state. A dephasing that acts solely on geometry in that **record frame** leaves a bare bit unchanged. Differentiating these proposals is essential to avoiding a hidden assumption about when the collapse happens.
