# A clock comparison compatible with one exact gain

The [two-bin gate](README.md) assumes geometry can occupy a packet of gains. There is a different experiment in the original sharp-gain theory. It measures a relative reading, which has a realization inside the matter fiber. It never projects the absolute value of $s$.

## 1. What survives the constraint?

In the fractional frame a state of gain $g$ has section $e^{-igs/\hbar}\psi$ with $\psi$ in the matter fiber. Under the change to the affine frame it becomes $e^{-igs/\hbar}U_s\psi$ for $U_s=e^{isK/\hbar}$. If $P$ is any matter projector then
$$
P(s)=U_s P U_s^\dagger
$$
maps those states back into the same sector. Projecting in this basis with both outcomes included is a valid alternative within that sector. Bare projection onto an interval of $s$ fails this test. The two operations are physically different.

For a concrete phase comparison let one internal two-state marker $A$ and a report bit $M$ have the same boost splitting $\hbar\omega$. On their effective code take $K=\hbar\omega(n_A+n_M)$, $n=(I-Z)/2$. An additive scalar or commuting spectator is harmless. The relative reading is the sign of
$$
X_A(s)=\cos(\omega s)X_A+\sin(\omega s)Y_A .
$$
This follows by conjugating $X_A$ with $U_s$, since the lower-left off-diagonal entry is $e^{i\omega s}$. The reading compares the marker's phase to a function of geometry. The frequency is a representation parameter supplied by the boost splitting, with no elapsed duration in the model. The observer is extended to include the marker and memory. Reading the marker alone at a geometry label and dephasing this joint relative observable are distinct operations.

The effective splitting is an assumption. The algebraic comparator below needs only two material qubits and dressing. They can, for example, be represented in the two disjoint current pairs of [the local calculation](../local/README.md). Without the two-level form of $K$ the conjugation still defines a physical projector, but a uniform sinusoidal interpretation need not hold. An exact isolated pair of discrete boost gaps in the continuum theory has not been proved.

## 2. A fully internal discriminator

Take the fractional matter density
$$
\rho=\tfrac14(I+cZ_A+bX_A Z_M),\qquad b^2+c^2<1 .
$$
It has full support. The report bit alone is exactly $I/2$ and guesses the sign of the relative reading with probability $(1+b)/2$. Include both branches of the relative-reading projection,
$$
\mathcal P(\rho)=(\rho+X_A\rho X_A)/2=(I+bX_A Z_M)/4 .
$$
The marker probabilities, the memory probabilities, and their matching probability agree between the alternatives. Their difference is $cZ_A/4$. The unitary that exchanges the two material qubits commutes with $K$ for equal splittings and acts within the fixed $G$ fiber. In its display description the $Z_M$ probabilities for yes are $(1+c)/2$ and $1/2$. The prior memory contents have moved to the marker. The signal is a difference in marker population, so it needs no separately calibrated phase in the readout. The charge exchanged in the **projection** itself is a different issue. That operation conserves the dressed constraint but need not conserve the matter boost separately.

At $b=c=3/5$ the score is **65%** for equal priors. This is optimal because the positive part of $cZ_A/4$ has trace $c/2$. In the eigenbasis of $X_A$ the model is exactly the real two-label matrix calculation in [Swap.lean](Swap.lean), with the two outgoing geometric labels there replaced here by the two marker labels, up to a basis change on the discarded output. With $b=0$ and $c=1$ the ideal score is 75%. At $b=1$ positivity forces $c=0$. For an unknown but fixed physical state the criterion is simply a nonzero population imbalance tested on the marker. It is not a claim of an advantage over all possible sources.

**Control.** Set $\omega=0$. All discrimination formulas still hold, although the physical projector is now independent of $s$. Thus the 65% score is evidence about a projective alternative on the marker. Its existence is insufficient evidence for either a running clock or an onset of time. By contrast, a random change of phase between different *absolute* clock readings leaves all the multiplication effects used here unchanged whenever such a change is defined on packets.

This is one reversible relation between a joint observable and a material report, without an assumed blank slot or a law for when the observer engages that relation. Acting on the marker alone and reading an untouched memory would give identical probabilities. Neither candidate singles out a direction for the swap.
