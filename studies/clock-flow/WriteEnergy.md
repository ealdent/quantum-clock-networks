# Can an energy-conserving apparatus make the write?

[Study 26](README.md) · [Two static terms](TwoCosts.md) · [One-site access](LocalChoice.md) · [Two-site access](JointChoice.md)

**In the two-cost model, an apparatus acting at a single site cannot write a 1 from a 0 if its joint operation conserves total energy for all inputs.** A pure blank memory does not remove the obstruction. The result needs an untouched remote system with both a blank and an occupied configuration. The operation must be the same for both configurations.

## Start with the system alone

In sign coordinates the excess above the common ground energy is $P=|00\ldots0\rangle\langle00\ldots0|$. For a legal local channel let $p=\sum_u |(M_u)_{10}|^2$ be the write probability on the local blank. For each embedded Kraus matrix $A_u$ we have $P A_u=(M_u)_{00} P$. Consequently
$$
 \sum_u A_u^\dagger P A_u=(1-p)P .
$$
Preservation of expected energy for **every** system input is equivalent, in this class, to zero write probability. The change can be invisible to any test restricted to the ground space.

## Include a reservoir

Allow an arbitrary finite apparatus and even an arbitrary proper block of sites. Write $S$ for the projection onto a blank local block tensored with identity on the apparatus. Let $B$ be the joint energy on this enlarged lab when the remote word is nonempty. When it is empty, the joint energy is $B+S$ up to irrelevant constants. This uses an additive apparatus energy independent of the remote word. Let the proposed lab operation be the same unitary $U$ in either case.

Conservation for the two inputs gives $[U,B]=[U,B+S]=0$, hence $[U,S]=0$. No amplitude connects blank and occupied sectors of the lab. This conclusion does not require a full-rank or stationary reservoir. The argument works for any linear operator satisfying both commutation identities. A ground-space-only rule would omit part of the second identity. A device coupled directly to the remote word need not act by the same $U$ in the two blocks.

For a normalized vector $v$ in the blank lab sector, including the initial apparatus, let $\eta_0=\|[U,B]v\|$ and $\eta_1=\|[U,B+S]v\|$. In units of the energy gap,
$$
 \Pr(\text{write}\mid v)=\|(I-S)Uv\|^2
 \le 2(\eta_0^2+\eta_1^2)\le 4\max(\eta_0,\eta_1)^2 .
$$
Indeed $(I-S)Uv=[U,S]v$ is the difference of the two error vectors. The estimate measures failure to commute on a vector. A small change in mean energy on that vector alone does not imply the premise.

**Equality at every probability.** Take one system site and one apparatus bit with energy $1/2$ when set. In system–apparatus order apply
$$
 |00\rangle\mapsto a|00\rangle+b|11\rangle,\qquad
 |11\rangle\mapsto-b|00\rangle+a|11\rangle
$$
and fix the other two basis vectors, with real $a^2+b^2=1$. On apparatus input 0 this preserves the legal sector. The local 1 stays set, and the local 0 is written with probability $b^2$. For $v=|00\rangle$ the two error vectors point in opposite directions with norm $|b|/2$. Both inequalities are equalities.

Thus a one-way change that looks free when checked only on allowed states requires a different implementation rule to make it physical. Which requirement is appropriate depends on whether the extra level is a real energy level or is excluded from the physical theory entirely.

## Verification

[SectorEnergy](formal/SectorEnergy.lean) proves the exact channel identity and its converse in the physical cost coordinates. [SectorApparatus](formal/SectorApparatus.lean) proves the two-block commutator lemma for any finite lab, the exact matrix zeros and the vector bound. [SectorSharp](formal/SectorSharp.lean) proves unitarity, preservation of an occupied input with blank apparatus, the write weight and the two squared errors. The block interpretation and reservoir assumptions are specified here. [static_operations.py](checks/static_operations.py) also checks the operator norms in the example.
