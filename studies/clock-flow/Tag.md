# What does a signal inside a stationary universe establish?

[Study 26](README.md) · [Snapshots and exchanges](Snapshot.md) · [Experimental assumptions](ObserverSources.md)

**An independent choice can rule out isolated readers.** A device can give a resident a perfect signal while respecting a conservation law. One stationary joint question can give the very same signal, with the command statistically independent of the input. The distinction depends on which systems the reader can touch.

## An example that succeeds every time

Pair a bit with a reference so that their readings agree. The resident compares them. With the device off they never disagree. With it on, a flip makes them disagree with certainty. One can add the same bit to every energy level and act within each level. The other degrees of freedom can have any finite spectrum. This construction uses two bit states of **equal** energy.

Suppose someone proposes that this is just two isolated parts of a shared source. One part receives the setting. An unchanged reader on the other part reports disagreement. No trials are dropped. This proposal predicts **the same** probability under either setting, whatever entanglement the source contains. It fails.

Now let a joint reader see the setting too. It can compare the original bits and invert the answer when the setting is on. It need never flip either bit. The same probabilities follow. This second explanation changes the access of the reader. It does not work if the resident has independently established isolation.

## The exact criterion

Use finite complex matrices. Write a normalized pure state of the system and reference as $\sum_{ij} M_{ij}|i,j\rangle$. A binary question on each side has projections $P,Q^{\mathsf T}$ for yes. The transpose makes operations on the right act by right multiplication on $M$. Disagreement has probability
$$
 g(M)=\|PM-MQ\|_{\rm HS}^2
     =\|PM(I-Q)\|_{\rm HS}^2+\|(I-P)MQ\|_{\rm HS}^2 .
$$
The squared Hilbert–Schmidt norm is the sum of squared absolute values of all entries. Perfect agreement means $PM=MQ$.

Write $K_l$ for every Kraus branch of a command, with $\sum_l K_l^\dagger K_l=I$. Its label need never be read. For a matched input the probability of disagreement is
$$
 r_K=\sum_l g(K_l M)=\sum_l\|[P,K_l]M\|_{\rm HS}^2.
$$
There is no cancellation. A branch matters precisely when its commutator acts nontrivially on the occupied part of the input. If $MM^\dagger$ is invertible, zero is equivalent to every branch commuting with $P$. The criterion concerns the whole channel. Changing Kraus representation leaves the probability unchanged.

**One reference for every question.** Take $M=I/\sqrt n$ in dimension $n>0$, and $Q=P$. Then
$$
 r_K=\frac1n\sum_l\|[P,K_l]\|_{\rm HS}^2 .
$$
The signal is nonzero exactly when some $K_l$ fails to commute with $P$. It is one exactly when $(I-P)K_l=K_lP$ for every $l$. A unitary command selected under the [previous symmetry and conservation tests](LinearMove.md) can signal precisely when the linear space of options contains a matrix that fails to commute with $P$.

For any Hermitian $A$, the joint state is stationary in the kernel of $A\otimes I-I\otimes A^{\mathsf T}$. One may shift the reference energy by a constant to make it nonnegative. The questions and the command conserve this charge if $P$ and every $K_l$ commute with $A$. This supplies a stationary witness **given** the matched reference and command access. It does not show how the resident obtains either one.

## Two operational assumptions give different answers

**Fixed remote effect.** Give the rival an arbitrary common state $R$, including hidden registers, and an arbitrary fixed remote effect $F$. The local branches $W_l$ may depend on the setting. If each commutes with $F$, completeness gives
$$
 \operatorname{tr}\left(R\sum_l W_l^\dagger F W_l\right)
 =\operatorname{tr}(RF).
$$
This excludes any such explanation of a nonzero signal, in every finite dimension. It assumes the common state is the same for each choice, the readout is fixed, and the report counts failures. Dropping trials can invalidate it.

**Fixed joint effect.** Put $D=P\otimes(I-Q)^{\mathsf T}+(I-P)\otimes Q^{\mathsf T}$. For each command $c$, form
$$
 E_c=\sum_l(K_{cl}\otimes I)^\dagger D(K_{cl}\otimes I).
$$
Then $0\le E_c\le I$. On the *original* state its expectation is exactly $r_{K_c}$, even for unmatched inputs. This is an operator identity for predicting the probability, with no fitting to the input. A single effect $\sum_c E_c\otimes |c\rangle\langle c|$ commutes with every sharp setting flag. For a product of the original state and an independent setting register with probabilities $p_c$, the joint probability of setting $c$ and disagreement is $p_c r_{K_c}$. Both the state and the effect respect the joint conservation law under the conditions above. The setting register is neutral.

This construction needs no order for the *readout*. It uses a particular coupling between the setting and what counts as disagreement. Treating that coupling as physically available requires a separate justification. Statistical independence of a stored setting also falls short of proving the resident can intervene on it. The signal alone does not verify the realization of a sequence.

## Evidence

* [Norm](formal/TagMass.lean), [comparison](formal/TagCompare.lean), [all outcomes](formal/TagChannel.lean), [tensor convention](formal/TagVector.lean), [charge](formal/TagCharge.lean) and [one reference](formal/TagBell.lean).
* [Isolated alternative](formal/TagParallel.lean), [exact decision](formal/TagDecision.lean), [certainty](formal/TagCertain.lean) and [energy-preserving flip](formal/TagFlip.lean).
* [Disagreement projection](formal/TagEffect.lean), [effect bounds](formal/TagPull.lean), [direct measurement](formal/TagDirect.lean), [common reader](formal/TagMenu.lean), [product source](formal/TagProduct.lean) and [joint statistics](formal/TagSuite.lean).
* [Complex matrix checks](checks/tag_signal.py) include nonunitary operations, changes of Kraus representation, unequal register dimensions and nonconstant charges. The physical readings of the hypotheses are interpretations.
