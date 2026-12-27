# A passive contact that stores the old interference signal

**An existence result within an engineered, reduced theory.** A change of material response can turn the angle correlation from the [previous ring](../../jt-memory/shell/README.md) into a conserved population difference on the same carrier. It can make the reduced bit exactly diagonal. It needs no prescribed duration, pulse or reset. One version is conserved for all remaining regular radii of an infalling ring. A second version is conserved over an **unbounded proper length outside the black hole**. There is a separate obstruction to reading it arbitrarily far out.

The distinction between existing and added physics is central. The JT matching, the quantum marker source and the gravitational phase mechanism are inherited. The contact, the exchange energy, the choice to quantize after mechanical reduction, and the placement of the source on a geometric section are inputs. The old observer with just free angular fields cannot do this. No macroscopic irreversibility or objective state reduction is derived.

## 1. What counts as a record

Compare the same material projector at different geometric sections, using the solution of the constraints to identify the states. The test has four parts.

1. **Acquisition.** The two hypotheses have identical memory marginals at the source. Some fixed binary report on that memory has different probabilities on the record region.
2. **Conservation.** Every allowed transfer between sections of the record region commutes with that report. With $P$ the yes projector, $(1-P)U P=P U(1-P)=0$. Ideal projective queries can be repeated in any order in the region with zero disagreement, for every state. This concerns the model's evolution and nondisturbing queries. An adversarial operation that breaks the symmetry is outside the test.
3. **Local classicality.** On the displayed degrees of freedom the density operators are diagonal in the same report basis, so ordinary joint probabilities suffice. We separate a cancellation at one section from diagonality throughout the region. It is stronger than constancy of the diagonal entries alone. It is weaker than objective collapse.
4. **Extent.** Say exactly where conservation holds and whether the corresponding material worldline has unbounded invariant length. An interval that ends at a singularity is different from one with unbounded length. Neither condition proves an unlimited number of physically realizable interrogations.

## 2. The ring and the one additional material law

Use the nonrotating circular reduction of gravity with negative cosmological constant and curvature radius one. The radius $r>0$ is the Jackiw–Teitelboim (JT) dilaton. The material ring is a point worldline in the reduced geometry. The two vacuum mass parameters are $m=0.016$ inside and $b=0.16$ outside. Put $\Delta=b-m=0.144$, $\kappa=4G_3$, $\epsilon=\kappa\hbar=10^{-6}$ and $u=1/r$. The underlying reductions are [Achúcarro and Ortiz, Eqs. (6)–(9)](https://arxiv.org/pdf/hep-th/9304068#page=4) and [Mann, Oh and Park, Eqs. (2.11)–(2.17)](https://arxiv.org/pdf/0812.2297#page=6). The device below is our additional model.

The memory pair has states $|1,2\rangle,|2,1\rangle$ of two rotors. $X$ distinguishes the two momentum assignments. $Z$ exchanges them, so its eigenstates are the symmetric and antisymmetric combinations. Both have the same total angular shift charge. We use Pauli matrices with this convention throughout. The marker $A$ lives on the ring and has additive action $0$ or $d$ according to $Z_A=\pm1$. It has no direct interaction with the memory. A sheet term of rest energy $j/(\kappa r)$ contributes $-\int N j/(\kappa r)\,d\lambda$ to the action, in addition to the internal canonical one-forms. $N\,d\lambda$ is invariant worldline length, with arbitrary parameter and lapse.

### The two contacts

Give each memory pair two nonnegative, bounded internal displacements $x,y\in[0,1]$. They are auxiliary variables with no independent kinetic term. At a given load $h$ their dimensionless energy is
$$
C(h;q,w,x,y)= h-\tfrac12+\tfrac{x^2}{2}-(h-q)x
                           +\tfrac{y^2}{2}-(-h-w)y .
$$
This is the energy of two oppositely loaded ideal elastic stops with channel-dependent linear costs $q,w$. The common $h-1/2$ is a physical prestress contribution chosen to match the old saturation energy and bound the pressure. It is retained in gravity. Each cost has eigenvalues 1 and 4. One is an occupation cost $Q=(5I-3X)/2$ and the other is an exchange cost $W_Z=(5I-3Z)/2$. On the two-mode code $Q$ can be the squared momentum number of the first rotor. $W_Z$ gives different energy to the symmetric and antisymmetric states. This requires an exchange interaction. It conserves total occupation, and is an extra internal matter term. No report-dependent feedback, selected angle measurement, or supplied rotation occurs.

Minimization gives $x=[h-q]_{[0,1]}$, $y=[-h-w]_{[0,1]}$ where brackets mean clipping. Define
$$
G(z)=
\begin{cases}
0 & z\le0,\\
z^2/2 & 0<z<1,\\
z-1/2 & z\ge1.
\end{cases}
\qquad
E(h;q,w)=h-\tfrac12-G(h-q)-G(-h-w).
$$
Any other displacements cost at least half the squared distance from the minimizer. This is an algebraic constitutive relation. No relaxation to a ground state, initialization of a controller, or assignment of a direction of motion is used. The idealization has removed the kinetic and fluctuation degrees of freedom of a real contact. That is a substantive limit.

For the quantum model use this reduced energy with the two $G$ functions evaluated separately by the spectral calculus. $Q$ and $W_Z$ do **not** commute. There are no simultaneous eigenvalues being assumed. At any $h$ at most one of the two terms is nonzero, since both costs are positive. The inactive displacement is zero throughout its spectrum. Thus this prescription also follows by eliminating the inactive side and reducing the other in its own eigenchannels. We do not equate it to quantizing a finite-mass elastic device and tracing it out.

Write $j_i=0.001/n +(\epsilon/3)(E_i-5/2)$ for each of $n$ pairs, $1\le n\le6$. Add the marker contribution to $\sum_i j_i$. In the two designs interchange which cost is on which side of the same contact.

| Design | Load $h(u)$ | Positive side $q$ | Negative side $w$ | Source |
|---|---|---|---|---|
| Infall | $100(7-u^2)/(7+u^2)$ | $Q$ | $W_Z$ | $u=0.025$ |
| Exterior | $100(1-1600u^2)/(1+1600u^2)$ | $W_Z$ | $Q$ | $u=2.49$ |

Both loads have the form $100(r^2-r_*^2)/(r^2+r_*^2)$ for a fixed material radius $r_*$. Thus they are functions of a local scalar of the reduced theory. They respond the same way on reversing the orientation of a solution. This is a purpose-designed dependence on geometry. In three dimensions it assumes circular symmetry and material sensitivity to circumference or strain. It is not predicted for arbitrary JT matter.

For $h\ge5$ the response is $q$. For $h\le-5$ it is $2h+w$. Between $-1$ and $1$ both stops are inactive and the response is a multiple of the identity. The force is continuous. Its derivative need not be. The two responses share an exactly degenerate interval in which the state in the original material frame is preserved up to a common phase. There is no basis reset at the degeneracy.

Infall matches the old single-pair action levels $0.0009995,0.0010005$ exactly through the horizon $u=2.5$. Thereafter the loading of the occupation cost decreases, ceases by $u=2.62$, and the exchange energy splits fully by $u=2.79$. Throughout $u\ge2.62$ every response commutes with $Z$. In the exterior design the record commutes for $u\le0.024$ and has full splitting at $r\ge43$. Its source is at $r=1/2.49>0.4$, just **outside** the outer gravitational radius. The large-radius solution is not an escape from inside a black hole. These are distinct devices. The sign of the radial velocity is never used to set the contacts.

## 3. Gravity with the contact included

For each instantaneous eigenvalue $j(r)$, the junction still gives, with $v=dr/(N\,d\lambda)$ and signed normal derivatives $\beta_\pm$,
$$
\beta_- -\beta_+=j/r,\qquad
\beta_\mp=\frac{\Delta r}{2j}\ \pm\frac{j}{2r},\qquad
v^2=\left(\frac{\Delta^2}{4j^2}-1\right)r^2+\frac{b+m}{2}+\frac{j^2}{4r^2}.
$$
This follows from the lapse variation in the [previous action](../../jt-memory/shell/README.md), since the new energy is independent of radial velocity. The radius variation changes. Now $K_- - K_+=-(j+u\partial_u j)/r^2$, by differentiating the unsquared jump on a moving branch. In units $2\pi\kappa r^2$ the surface energy density and pressure are respectively $j$ and $p_*=j+u\partial_u j$. Keeping the old equation of state during contact would give the wrong force.

Here $-199\le E\le4$, $0\le\partial_h E=1-x+y\le2$ and $0\le -u h'(u)\le100$. For $0\le d\le0.0586$ and up to six pairs,
$$
0.00059<j<0.060,\qquad 0<p_*\le j.
$$
For the optional resonance search $d\le0.061$ the upper bound becomes $0.063$ and the same positivity and pressure estimates apply. The energy and pressure bounds are useful checks, not a microscopic causal elasticity model. They also imply $v^2>0$ at all radii. The positive exterior normal condition $j^2u^2<\Delta$ holds on the entire exterior solution and during conversion in the infalling solution. For deeper infall the signed normal can change sign in the trapped region. There $|v|>|\beta_+|$, so $\log[(\beta_-+|v|)/(\beta_++|v|)]$ continues regularly at each $r>0$. No reflection through $r=0$ is presumed.

### Stationary identification of the quantum states

Use the same reduced first-order radial constraint as in the prior study. In a common material basis its momentum is the spectral function
$$
P(r,j)=\kappa^{-1}\log\!\frac{\beta_-+|v|}{\beta_++|v|},
\qquad \partial_j P=\frac1{\kappa r |v|}
$$
on one orientation up to a common radial gradient. The other orientation changes the sign of relative phases. The partial derivative is at fixed radius, so it also holds for the variable material law. Matching radial solutions is a unitary identification on this branch. This is quantization **after** reduction. We have not proved equivalence to a fully quantized gravitational theory with fluctuating shell shape, contact motion, topology changes, or a second radial branch.

Let $H=h$ for infall and $H=-h$ for the exterior. The instantaneous difference in the two occupation costs, in units of $\epsilon$, is
$$
g(H)=[G(H-1)-G(H-4)]/3\in[0,1].
$$
It is nondecreasing in $H$ and vanishes on $H\le1$. During this part of the solution, all occupations commute. The relative phase magnitude between adjacent joint mode weights for a fixed marker and spectator assignment is exactly
$$
\theta=\int_{\mathcal I}g(H(u))\int_0^1
\frac{dt\,du}{\sqrt{W(j_-(u)+t\epsilon g(H(u)),u)}},\qquad
W(j,u)=\frac{\Delta^2}{4j^2}-1+0.088u^2+\frac{j^2u^4}{4}.
$$
Here $j_-$ is the lower of the adjacent instantaneous action eigenvalues including all spectator contributions. $t$ interpolates between eigenvalues. It has no time interpretation. $\mathcal I$ is $[0.025,2.62]$ for infall or $[0.024,2.49]$ for the exterior. Extending the integral within the region of zero weight adds nothing. This finite difference includes the gravitational response to each occupation. On a prescribed common path an additive marker phase would cancel from the memory. At and beyond disengagement all further transfers are diagonal in the joint $Z$ basis, so no subsequent phase can change a sign probability.

[check.py](check.py) bounds this integral by rational rectangular sums with outward-rounded square roots. For positive weight, all interpolated actions are between $0.001+d+n\epsilon(e_{\min}-2.5)/3$ and $0.001+d+n\epsilon/2$ with $e_{\min}=1/2$ for infall and $-199$ for the exterior. Use $d=0$ for the low branch. $W$ increases with $u$ at fixed $j$ and decreases with $j$ when $j^2u^2<\Delta$. Independently extremizing the gap and kernel on each subinterval is conservative. The intervals below cover every adjacent difference, with up to six carriers.

| Design | Low marker phase $x$ | High marker phase $y$, $d=0.0586$ |
|---|---:|---:|
| Infall | [0.035167, 0.035432] | [3.206328, 3.209113] |
| Exterior | [0.020427, 0.034339] | [3.078883, 3.132771] |

Thus $|x|\le0.036$ and $|y-\pi|\le0.068$. The numerical enclosures use rational arithmetic, including the prior Mathlib bounds on $\pi$. They are not Lean evaluations of the integrals.

## 4. From the interference signal to a classical population

For one pair take the exact [parity source](../../jt-memory/record/README.md)
$$
\rho=(I+c Z_A Z)(I+t X_A X)/4,\qquad
\rho'=(\rho+X_A\rho X_A)/2,\qquad c=t=3/5 .
$$
The marker sign $X_A$ interchanges the two action states. $\rho'$ describes an unread measurement of this superposition sign. It is a map on the reduced solution data at the source, including the gravitational dressing needed to change the radial momentum. The measurement is the hypothesis being tested. We do not derive a mechanism that performs it. Both hypotheses have the same distribution of material action labels and the same two gravitational masses. The source has eigenvalues $(1\pm c)(1\pm t)/4$ and the memory marginal is exactly $I/2$. The memory already predicts $X_A$ with 80% reliability in its $X$ basis. Its $Z$ probabilities cannot distinguish the candidates at the source.

The diagonal marker blocks enter with equal probabilities and memory biases $\pm c$ along $Z$ in $\rho$, or zero in $\rho'$. By the end of the occupation-sensitive region the Bloch components along $Z$ and its transverse partner, up to an orientation convention, are
$$
s=\tfrac3{10}(\cos x-\cos y),\qquad
a=\tfrac3{10}(\sin x-\sin y).
$$
The third component is zero. Both transverse and longitudinal components vanish for the projected alternative. The same physical exchange sign that was transverse to occupation is now a population sign of the material energy. The dynamics did not assume a gate that reads the phase. The contact removes the old splitting and opens the other one. Since the new term commutes with $Z$, it cannot change either sign probability.

For equal prior odds, guessing coherent on plus gives
$$
P_{\rm sign}=\tfrac12+\tfrac{s}{4}
\ge \tfrac{13}{20}-\tfrac3{80}\big[x^2+(y-\pi)^2\big]>0.64977.
$$
This is the **ideal exchange sign of the pair**. The older coarse sign of angular alignment is a different observable. It compresses to $(2/\pi) Z$ on this code, giving a lower score above 59.53%. Its extension outside the code need not be conserved. The claim of sharp repeatability concerns $Z$ itself.

An adversarial projected source does not need the same old memory. On this one-pair code any state invariant under the marker exchange has identical action-diagonal blocks. The [disk inequality](../../jt-memory/shell/Witness.lean) bounds its sign mean by $|\cos((x-y)/2)|\le0.052$, including arbitrary old memory polarization and spectator correlations that leave the phase law unchanged. The bound holds separately for both signs of the memory cost ordering. Against any such null, the fixed coherent example still gives over **63.677%** success. There is no uniform converse for every coherent state. The older source with discarded component proportional to $Z_A\otimes I$ remains invisible.

### When is the state itself diagonal?

**One pair with no extra memory.** Vary the marker action increment $d$ as a fixed material parameter. $x$ is unchanged. The integral $y(d)$ is continuous by a uniform positive lower bound on $W$ and continuity of the contact. [check.py](check.py) brackets $x+y(d)=\pi$ between $d=0.056$ and $0.061$ for each design. Thus some device within each interval has $a=0$ exactly, regardless of orientation. Its score exceeds 64.99%. The two marker blocks have opposite residual components at the matching section, so their sum is diagonal there.

**After matching, the marker-dependent exchange splitting can rotate these two residual components by different amounts.** Cancellation at a single section alone does not guarantee a diagonal reduced state on the entire record region. The precise resonance conclusion without additional degrees of freedom is diagonality at matching and exact population conservation everywhere on the record region. A uniform bound on the transverse length later is $(3/10)(|\sin x|+|\sin y|)$, at most 0.0312 at the nominal calibration. Its contribution to the trace distance from the dephased pointer is at most 0.0156. To obtain exact diagonality throughout, use the following symmetry.

**A fully mixed internal label.** Let a conserved two-state material label select which rotor couples to the occupation cost. Its state is $I/2$ independent of the source. It is unobserved, has no ready value and need never be reset. The two transfer laws are related by conjugation by $Z$ because $ZXZ=-X$. The diagonal marker blocks of the source commute with $Z$. The transfer later in the exchange region also commutes with $Z$. Thus tracing over the label gives $(\sigma+Z\sigma Z)/2$ on the displayed pair at every section for the specified candidate sources. This eliminates the off-diagonal component exactly, preserving $s$. The label's own energy contribution is included via the cost it selects. It is a degenerate label outside that coupling. This assumes access to a two-way material symmetry and a specified mixed distribution. It is not assumed for the general stability or population calculations. Coherence can survive in the joint state.

[Storage.lean](Storage.lean) checks the population, reversal, residual, resonance and conservation inequalities. [The three-pair analysis](../copies/README.md) gives exact diagonal joint reports with one mixed sign per pair. It needs no extra controlled copying interaction. Each auxiliary pair already contains a noisy old correlation. Without the extra correlations those two reports give 50%. At full rank, perfect duplicates are impossible if the disagreement subspace is physical. This is finite, noisy redundancy on one sheet.

## 5. What kind of permanence?

**Infall.** The material exchange sign is fixed from $u=2.62$ through every finite larger $u$. The corresponding worldline has finite remaining proper length, since $|v|\ge\sqrt{0.088}$ and $r$ has finite range. The gravitational model has a singular endpoint, and this calculation does not propagate through it.

**Exterior.** For $r\ge43$ the material law gives a constant action eigenvalue $j$ for each joint sign and marker channel. Put $A=0.144^2/(4j^2)-1$. For $0.00059\le j\le0.063$,
$$
0<A\le16000,\qquad
0<|v|=\sqrt{A r^2+0.088+j^2/(4r^2)}\le130 r .
$$
Consequently the invariant length between the indicated sections satisfies
$$
\ell(43,R)=\int_{43}^R\frac{dr}{|v|}\ge\frac{\log R-\log43}{130}.
$$
For any proposed bound there is a larger finite section exceeding it. [Exterior.lean](Exterior.lean) proves this for the actual integral. The large-radius end is not a reflecting wall inserted at finite radius. There is no asymptotic controller or replay schedule. The proof is branchwise and uniform in every occupied channel. One need not assign a single classical trajectory or a sharp length to the superposition.

The existence of this branch and the choice of data near its compact end are physical boundary assumptions. Reversing the sign of the radial momentum conjugates the relative phases, leaves the record scores invariant, and interchanges the temporal reading of the two ends. Exact conservation holds in both directions along the record region. This does not give a rule that an observer must travel toward increasing radius. A reflecting cutoff, a recollapsing solution, or boundary conditions disallowing this end change the question.

### The cost of reading very late

The measured sign survives in the exact equations, but its material energy difference $\epsilon/(\kappa r)=\hbar/r$ tends to zero. This weakening is structural. On an ordinary exterior end at fixed masses, even a general nonnegative sheet energy obeys
$$
\kappa M=\beta_- -\beta_+=\frac{\Delta}{\beta_-+\beta_+}\le\frac{0.08}{r}\qquad(r\ge43).
$$
Both positive normals exceed $0.9r$. A nonvanishing uniform absolute material gap is impossible there. One cannot assume an arbitrarily powerful auxiliary reader on the same shell.

A stronger operational bound holds for additions whose entire action spectrum remains in $0<j\le0.063$ with the same mass parameters and the same first-order quantization. Allow an arbitrary finite internal reader, including noncommuting basis changes in its action operator. Use a fixed physical frame with no other derivative connection or external input. In inverse radius the instantaneous radial generator has spectral diameter
$$
\frac1\epsilon\int_{j_{\min}}^{j_{\max}}\frac{dz}{\sqrt{W(z,u)}}
\le \frac{2(0.063)}{\epsilon}=126000,
$$
since $W\ge1/4$. Subtract the midpoint, a common phase. From radius $R$ to **any** larger section the unitary differs from a scalar multiple of identity in operator norm by at most $63000/R$, integrating the centered generator. This bound applies even when different radii have noncommuting generators. Trace distance from the original state is at most the same bound, by expanding the difference of unitary conjugations and using the trace norm.

Suppose the reader's answer probabilities were equal under the two alternatives at $R$. Then its newly acquired equal-prior score anywhere beyond $R$ is at most
$$
\boxed{P_{\rm new}\le\min(1,\tfrac12+63000/R).}
$$
For example $R=1{,}260{,}000$ permits at most 55%. More generally the gains in disjoint intervals telescope against their total inverse-radius width. An unlimited sequence of fresh acquisitions with a fixed positive advantage is impossible under these bounds. A bit that already carries the signal at $R$ is outside the equal-probability premise. A formal instantaneous projector is also different from building an additional reader. These are resource bounds, not a claim that every finite radius admits an optimal physical measurement. [Access.lean](Access.lean) verifies the mass ceiling, the spectral diameter integral, the acquisition arithmetic and telescoping step.

## 6. Rounding the ideal contact

The [analytic obstruction](../rigidity/README.md) is relevant. An exact plateau cannot be approached by pretending that all microscopic forces are analytic while the new record becomes exactly constant beyond a finite point. Here $G$ is continuously differentiable but fails real analyticity at the stops. The ideal contact violates a specific premise of that obstruction.

One can remove the sharp stops and still obtain an arbitrarily accurate **uniform approximate** record. Replace each $G$ by
$$
G_\delta(z)=\int_0^1\delta\log(1+\exp((z-s)/\delta))\,ds,\qquad \delta>0 .
$$
This is an analytic response. The old $G$ is the same integral using $(z-s)_+$. The pointwise excess lies between zero and $\delta e^{-|z-s|/\delta}$. Extending this latter integral to the full line gives the uniform error $2\delta^2$. The derivatives lie in $[0,1]$, so the pressure estimates survive with the corresponding small spectral slack. The two contact terms now act simultaneously in noncommuting bases. Treat the sum as a matrix. It differs in operator norm from the ideal total $j$ by at most $4n\epsilon\delta^2/3$. For $n\le3$, $\delta=0.001$ the spectrum is still well inside $0<j<0.063$.

In a fixed marker and label block let $D=2^n$. The generator's scalar derivative with respect to $j$ has magnitude at most $2/\epsilon$. For Hermitian matrices this gives the same Lipschitz bound in Hilbert–Schmidt norm. In the two eigenbases the entries of the difference of functions are the corresponding eigenvalue differences of the functions times the basis overlaps. Squaring and summing proves the claim, including degenerate eigenvalues. The operator norm of the generator error is therefore at most $(2/\epsilon)\sqrt D\,4n\epsilon\delta^2/3$. Integrate the unitary difference in the interaction representation. The entire exterior branch between the source and arbitrary large radii has inverse-radius width below 2.49. For $n\le3$ this gives
$$
\|U_\delta-U_0\|\le 2.49\,(8/3)\sqrt{2^n}\,n\delta^2\le 0.000060 .
$$
The bound applies to every subinterval as well. It is uniform over the same unbounded radial end. At fixed material sign the loss of success is at most 0.000060. Between any two formerly locked sections, the wrong-sign transition amplitude is at most 0.000060 since its ideal counterpart vanishes. Thus ideal sharp rechecks disagree with probability at most $3.6\times10^{-9}$ per comparison, even for old correlations. No independence across repeated queries or infinite probability-one survival follows. The mixed-label symmetry still diagonalizes the reduced signs in this model.

This bound concerns a specific smoothing and a restricted class of integrated perturbations. It is not protection against arbitrary noise, a finite temperature bath or an external force acting at a constant rate per unit proper length. The action-to-generator argument and perturbation theory are written mathematics. [Access.lean](Access.lean) includes the scalar hinge estimate and numerical budget. [Contact.lean](Contact.lean) proves the static elastic minimum, exclusivity, level bounds and stress inequalities. Only the stated reductions have been verified in Lean.
