# When can hidden phases replace a controlled operation?

[Study 26](README.md) · [The two-clock decoder](SourceSign.md) · [Coherent commands](Commands.md) · [Inventory](lean.tsv)

**A single controlled unitary has a classical phase explanation exactly when it leaves the input density unchanged.** Several unitaries can share one such explanation exactly when they also commute on the occupied space. This statement keeps the readouts fixed. The same positive source components must work at every setting.

## What is held fixed

Let $R$ be the visible density. For each setting $s$ compare the two arms of a coherent command. Their resolved matrices are
$$
  K_{si}U_s/\sqrt 2,\qquad T_{si}/\sqrt 2
$$
with $U_s$ unitary and each family $K_s,T_s$ complete. An answer can include all the resolved labels of an instrument. Both arms, all answers, and the remaining system are retained. The reference arm is essential to this test.

A rival has a hidden classical label $d$ with positive, possibly subnormalized source components $W_d$ summing to $R$. The label can be correlated with the visible source. The assignment is independent of the setting. For each $s,d$ let $z_{sd}$ be any complex phase. The rival uses $z_{sd}K_{si}$ in the first arm in place of $K_{si}U_s$, with the same reference arm. The phase can depend on the command and the source label. It is common to all answers of that arm. No restriction on the finite number of labels or the ranks of the components is needed.

## One projector decides the comparison

For a given setting form the isometry with arms $-K_iU/\sqrt2,T_i/\sqrt2$. Take the projection onto its range. This is a question about the joint output in a single state. It commutes with all common Hermitian charges if the operations commute with those charges and the records are neutral. The proposed output gives zero. The rival's probability is
$$
 e=\frac14\sum_d\|(U-z_d I)\sqrt{W_d}\|_{\rm HS}^2 .
$$
Indeed the overlap of the two isometries on component $d$ is $(I-z_d U^\dagger)/2$. Thus equality requires $U W_d=z_d W_d$ for every component. Conversely this condition fixes every output matrix element, including the coherences between arms. It works simultaneously between different settings as well. One exact zero probability suffices for the algebraic conclusion within this class. A finite collection of no-click outcomes cannot establish that probability exactly.

## Several settings

For any finite family the exact criterion is
$$
 [U_s,R]=0,\qquad (U_s U_t-U_t U_s)R=0 \quad\text{for every }s,t .
$$
Necessity follows by exchanging the scalar phases on each component. For sufficiency split $R$ along the spectral projections of one $U_s$ and repeat within the resulting components. This requires no simultaneous diagonalization on unoccupied states.

The key step is that $U_s$ commutes with $U_t R$ even if it fails to commute with $U_t$. The spectral projections of $U_s$ therefore commute with $U_t R$. For each such projection $P$ the positive component $PR=RP$ still commutes with $U_t$. Every operator annihilating the initial source still annihilates the components. Induction now works. The same construction also maintains every common commuting charge and exact zero sector.

## Two clocks

For the balanced clock mixture the [one-question decoder](SourceSign.md) has exactly the same action on the occupied input as the calibrated readout with the relative half-period shift in one arm. The phase criterion therefore applies even to arbitrary finite decompositions of that source. The allowed phases on nonzero components are fixed by the action of the shift.

For a second setting exchange $|00\rangle$ and $|11\rangle$, fixing the other two states. Both operations conserve total charge and leave the mixture unchanged. Each by itself can be represented by a hidden phase. Their actions on the occupied sector are the two Pauli matrices $Z,X$. Reversing their order reverses the sign there. They fail the joint criterion. A fixed hidden classical label cannot replace both controlled operations through the specified readouts.

The inference assumes the same preparation and calibrated readouts at both settings. It does not exclude quantum information in the hidden system, an additional operation on the outputs or a direct stationary state carrying the whole correlation. It does not identify which operations occur in nature.

The [exact noisy comparison](PhaseDisk.md) quantifies this obstruction and gives a classical source attaining the optimal rates.

## Verification

* [Isometries](formal/PhaseLawIso.lean), [overlap](formal/PhaseLawInner.lean), [projection](formal/PhaseLawScore.lean), [mixture](formal/PhaseLawDecision.lean) and [exact equivalence](formal/PhaseLawMatch.lean).
* [Spectral projections](formal/PhaseSpectrum.lean), [positive split](formal/PhaseSingle.lean), [restricted commutation](formal/PhaseSupport.lean), [component properties](formal/PhasePieces.lean), [construction](formal/PhaseSplit.lean), [necessity](formal/PhaseNecessary.lean) and [family criterion](formal/PhaseFamily.lean).
* [Clock obstruction](formal/PhaseClock.lean), [coherences across settings](formal/PhaseCoherent.lean) and [connection to the clock experiment](formal/PhaseControlled.lean).
* [Numerical check](checks/hidden_phases.py) tests singular and full inputs, unitaries failing to commute off the support and the exact projection error under arbitrary phase changes.
