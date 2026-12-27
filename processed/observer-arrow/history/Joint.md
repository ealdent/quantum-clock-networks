# Two individually silent clock displays select opposite orders together

**No order is preferred between the two end-to-end lists when either display is hidden. Compare the displays and a unique list wins. Agreement selects one order, disagreement its reverse.** All four display pairs occur equally often in the same equilibrium state. The winning direction is available to an internal observer as a repeatable parity measurement. There is no external choice of axis, programmed direction bit, blank memory or selected clock value.

The result is about which hypothetical history best agrees with an unordered collection of records. The same list can win with **zero transmission between the ranked cells**. The distinction survives coupling the clock to the observer and a remote archive.

## 1. Four physical spins suffice for the clock and its two readers

The clock is a pair $C,B$. The records are the ordinary $Z$ signs of two other spins $L,R$. All are part of one dimensionless energy operator

$$
H=-a(Z_C Z_B+X_C X_B)-b(Z_C Z_L+X_B Z_R),\qquad a,b>0 .
\tag{10}
$$

The joint density matrix is proportional to $e^{-H}$. Both record signs commute with $H$. No term couples them directly. They measure complementary axes on distinct clock spins. The bare energy treats the two axes identically. Each measured clock sign has bare transition gap $2a$ as in [the clock test](Reader.md). The term “measure” here means a physical coupling yielding a predictive, stable pointer. A writing event is not assumed.

Use these clock signs in the [history construction](README.md), in the following coordinate convention. On both clock spins rotate the reference frame to the two bisectors

$$
Z'=(Z+X)/\sqrt2,\qquad X'=(Z-X)/\sqrt2,\qquad
K_z=Z'_C Z'_B,\quad K_x=X'_C X'_B.
$$

These two correlations commute. The bare energy is still $-a(K_z+K_x)$. We have specified a relative orientation between the axes in the candidate tests and the axes seen by the displays. This is a necessary calibration in this example. Choosing the original $Z,X$ directly for the two correlations instead would give no preference, even with both signs known.

Let $\ell,r=\pm1$ be the recorded values. In that block write $-H=P+Q$ with

$$
P=aZ_C Z_B+brX_B,\qquad Q=aX_C X_B+b\ell Z_C.
$$

Every term of $P$ commutes with every term of $Q$. Within each factor the two signs anticommute. Thus $P^2=Q^2=\omega^2 I$ with $\omega=\sqrt{a^2+b^2}$. The traces of $P,Q,PQ$ vanish. Every block has the same partition sum $4\cosh^2\omega$, so $\ell,r$ are independent fair signs. Their conditional clock state is exactly

$$
\rho_{\ell r}=\tfrac14(I+P\tanh\omega/\omega)(I+Q\tanh\omega/\omega).
$$

Set $\xi=a\tanh\omega/\omega$, $\nu=b\tanh\omega/\omega$. Expansion gives

$$
\begin{aligned}
\langle Z_C\rangle_{\ell r}&=\ell\nu,& \langle X_B\rangle_{\ell r}&=r\nu,\\
\langle Z_C Z_B\rangle_{\ell r}&=\xi,&\langle X_C X_B\rangle_{\ell r}&=\xi,\\
\langle Z_C X_B\rangle_{\ell r}&=\ell r\,\nu^2,&
\langle X_C Z_B\rangle_{\ell r}&=0.
\end{aligned}
$$

Hence the clock contrast is

$$
\boxed{\langle K_z-K_x\rangle_{\ell r}=\ell r\,\nu^2.}
\tag{11}
$$

Each display guesses its own clock sign with probability $(1+\nu)/2$. The order-selecting signal is the **product** of the two normalized guessing advantages. The signs remain valid when read without disturbing the equilibrium ensemble. No pure subspace has been selected by hand. At any finite strengths the state is full rank before conditioning. Conditioning on a displayed value is a mathematical restriction to an already occupied sector.

## 2. What the observer can learn

Use the same interacting tests and report observables as in equations (1) and (2) of [the ordering proof](README.md), with $K_z,K_x$ as above and $\lambda=uv$ for the quality of the test cells.

| Accessible information | Neighboring score difference | Best global list |
|---|---:|---|
| Neither display, or either display alone | 0 | Forward and reverse tie |
| $\ell=r$ | $+\nu^2\lambda(2+\lambda)/8$ | Forward only |
| $\ell\ne r$ | $-\nu^2\lambda(2+\lambda)/8$ | Reverse only |

The observer does not have to perform the hypothetical sequences. Under the specified calibration, reading just $Z_L Z_R$ gives the winning orientation. The proof holds for any finite path length. All unconditioned individual cell reports and both individual displays are fair. More strongly, the entire state of the test cells is independent of the display pair in this version. The conditional ranking changes because the questions are joint observables of clock and cells.

For $a=\log 2$, $b=\sqrt3\log 2$, $u=v=4/5$ we obtain $\xi=15/34,\ \nu=15\sqrt3/34$. A single display is 88.21% reliable for its own clock sign yet silent about the selected direction. The joint contrast magnitude is $675/1156$ and the neighboring score difference has magnitude $891/7225\approx0.12332$. If two additional independent symmetric readout errors have rates $e_L,e_R$, the contrast inferred from the noisy signs is multiplied by $(1-2e_L)(1-2e_R)$. The hidden signs are uniform, so conditioning on the displayed noisy signs gives precisely these posterior factors.

This is an instance of *selection* of a direction by a relative measurement. The two signs commute with the law and exist as sector labels in the density matrix. A nonselective reading leaves the equilibrium state unchanged. Conditioning produces opposite best descriptions in equally populated sectors. There is no unconditioned preference and no claim that one answer comes into existence at a first tick.

## 3. Replace one display by a remote archive through the actual target

The observer may be unable to see $L$. Couple $L$ to site 1 of the [five-spin chain](Bridge.md). More precisely, keep (10), include the sites $1,\ldots,5$, the conserved setting $T$ at site 3 and archive $F$ at site 5 from (9), and **replace** the direct $Z_C Z_1$ contact of (9) by $-b_0 Z_L Z_1$. The clock attachment, setting, target and archive are all in the same energy. Start the calculation with $\epsilon=0$ in (9) so the test cells factor. The separate case with a connected graph is below. These are comparisons of laws, with no switch turned on in time.

Because $Z_L$ is conserved, at fixed $\ell,r$ the clock and the chain factorize. The chain partition sum is independent of $\ell$ by simultaneous reversal of all its signs including $T,F$. Thus the clock calculation is unchanged and $r$ is independent of the whole chain and $\ell$. Let

$$
m=\langle Z_L Z_F\rangle .
$$

The positive path proof in [Bridge.md](Bridge.md) gives $m>0$ at positive actuator polarity. The chain is a tree of $ZZ$ bonds with possible additional $XX$ interactions. Changing the polarity reverses $m$. Deleting the $ZZ$ link between 3 and 4 sets $m=0$ even with its $XX$ coupling retained. No direct link from the clock to $F$ bypasses the target.

With access to the pointer sign $r$ and the archive sign $s$ but no access to $L$, averaging (11) with $\mathbb E[\ell\mid s]=ms$ gives

$$
\boxed{\langle K_z-K_x\rangle_{r,s}=rs\,m\nu^2.}
\tag{12}
$$

Thus the remote pairing selects a unique order, the opposite polarity reverses it for the same report pair, and a cut kills the preference. Each of the two accessible signs by itself still gives a tie. Both commute with the law. The correlation with the **hidden** parity is noisy. The statement of uniqueness concerns the best list for the ensemble *conditioned on the accessible signs*. It is not certainty about the hidden value of $\ell$ in each realization.

For $b_0=g=c=|J_i|=3/2,\ k_i=1/4$, positive polarity and the clock and cells of Section 2, the exact interval calculation gives

| Comparison | Certified value, rounded |
|---|---:|
| Hidden display to remote archive correlation $m$ | 0.542876 |
| Reconstructing hidden parity from the remote pair | 77.1438% |
| Adjacent score gap from the remote pair | 0.06695 |
| Difference in target-positive probability at opposite settings | 81.0709 percentage points |
| Archive guesses the internal setting | 83.2695% |
| Memory and archive jointly guess the actuator polarity | 79.9564% |

Here $m$ follows from a different trace than in [the direct attachment](Bridge.md). The bit that enters the chain is now a conserved sign, so its transverse field in the chain calculation is zero. Both attachment designs are checked separately.

### One connected example

For $n=12$ the unperturbed global score lead given $r,s$ is greater than $1/250$ by (6) of the ordering proof and the interval bound for $m$. The neighboring gap exceeds $1/20$. Add the terms $V$ of (9) with $\epsilon=1/14000$. Their total norm is at most $0.001$. They commute with both available signs, so the trace-distance proof in [Bridge.md](Bridge.md) applies separately to the normalized equilibrium in **each** fixed $r,s$ sector. It applies also at fixed setting. The linked graph is connected and pairwise. All four winning orientations persist with all-list leads above $0.003$ and adjacent gaps above $0.049$. The target contrast remains above 80.97 percentage points. The proof of the individual-display ties and exact formula (12) was for $\epsilon=0$. The perturbed bound permits small single-display biases. The two-polarity reversal at fixed accessible signs still follows by conjugating the right-hand spins and the archive.

## 4. What this does and does not establish

* A single, time-independent law can make an ordering depend on an observable joint record while neither part establishes a direction on its own. Even the parity can be read without changing either conditional equilibrium.
* A real target contact can be necessary to *transmit evidence of which ranking fits*. This is quite different from requiring transmission along the ordered path. At $\epsilon=0$ that path has zero coupling between cells even though the full score preference is present.
* The score uses a specified family of noncommuting tests and a chosen record comparison. The equipment knows how to compare signs. There is no derivation of that equipment, of a single realized outcome, of initiation, or of why the selected orientation should be experienced as future-directed. The two signs are conserved and the relation between them can be described as a static correlation.
* The result is reversible under swapping which subsystem is used to predict another. For instance the archive predicts the setting exactly as well as the setting predicts the archive. The construction should therefore be counted as evidence for relational inference and against treating inference alone as proof that measurement creates time.

[Joint.lean](Joint.lean) checks commuting factors, the bisector identities, pooling, the error model and numerical gap. [check_joint.py](check_joint.py) constructs the physical 16-dimensional matrices over rational numbers with $\sqrt3$, checks their products, and traces all four conditional blocks and both one-pointer reductions. [check_bridge.py](check_bridge.py) supplies rigorous intervals for the attached chain. The thermal, path, conditioning and continuity reductions are written proofs.
