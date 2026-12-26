# Can the stationary state identify an operation and its blank?

[Study 26](README.md) · [Apparatus test](StationaryMeter.md) · [Where the factors came from](TwoCosts.md)

**Yes, in a family that can encode every finite channel on a fixed data system.** Assume a tensor product of a register and data. Supply the stationary state of the joint system, with no label on any register direction. A single rule identifies one direction as the blank and gives a quantum channel on *all* data inputs, including inputs no one has prepared. In the simplest realization, the unitary that would carry out this operation on a blank acts as identity on the entire support of the stationary state.

Here the word *blank* means the input selected by the following inference rule. Its selection implies nothing about which state once existed or what a resident can prepare.

## What to look for

Let $n$ be the data dimension. All spaces are finite, and $n>0$.

1. Check that the given state is $G/n$ for a rank $n$ orthogonal projection $G$. Equivalently, $G$ is the ground projection of $I-G$, and the state is uniform on the ground space.
2. Find the most probable pure register direction $v$, using only the register marginal. Require a unique ray. Write $X\psi=v\otimes\psi$. Require $X^\dagger G X=I/2$. This says the register probability is $1/2$ and the data conditioned on that result are maximally mixed.
3. Set $F=2G-I$ and $Y=FX$. Trace out the register in $Y M Y^\dagger$. This is the inferred channel on any data matrix $M$.

The uniqueness requirement is for selecting $X$. Once $X$ is given, the rank and compression tests alone are necessary and sufficient for a **unique** isometry $Y$ with

$$
X^\dagger Y=0,\qquad
G=\frac12(X+Y)(X+Y)^\dagger.
$$

Indeed, that equation forces $2GX=X+Y$. Conversely $F$ is a unitary involution, so $Y$ has the right length. The compression makes the two images orthogonal. The sum lies in the range of $G$, and the ranks agree. The rule includes a substantive model choice, namely the equal weights of these two orthogonal copies.

Changing $v$ by a phase changes $Y$ by the same phase. Arbitrary unitary changes of register coordinates carry the optimization along and leave the channel invariant. A labeled instrument also needs a choice of which distinctions in the output register can be read.

## Which channels can be put there?

Start with a finite Kraus list $K_l$ with $\sum_l K_l^\dagger K_l=I$. Use an auxiliary register with one extra direction $b$ and write

$$
X=|b\rangle\otimes I,\qquad Y=\sum_l |l\rangle\otimes K_l.
$$

Form the symmetric projection above. Erase the register basis. Suppose every $K_l$ is traceless and the matrices do not all lie on one complex line. Then the most probable register ray is uniquely $b$.

Here is the strict part of the argument. For a trial slice $Z=|w\rangle\otimes I$, $\|w\|=1$, put $c=\langle b,w\rangle$, $q=1-|c|^2$, $U=Z-cX$. Tracelessness kills the interference term in the probability. The exact identity is

$$
\|qY-UU^\dagger Y\|_F^2
= q\big(n-2\operatorname{tr}(Z^\dagger G Z)\big).
$$

At a tie with $b$, either $q=0$, or $Y$ factors as $(|w\rangle-c|b\rangle)\otimes V$ for one matrix $V$. This last possibility would put all the $K_l$ on one line. A traceless single unitary indeed gives a tie. For the identity channel with one branch, the most probable ray is a superposition of the two register directions.

**One extra neutral data qubit suffices universally.** Use two branches per original label,

$$
\widetilde K_{r,l}=|1-r\rangle\langle r|\otimes K_l,\qquad r\in\{0,1\}.
$$

They are traceless. A nonzero $K_l$ gives two linearly independent matrices. They still satisfy completeness, and their energy transfers agree with those of the original branches. On discarding that qubit, for *every* matrix $M$ on qubit and data,

$$
\operatorname{tr}_{\rm bit}\widetilde\Phi(M)
=\Phi(\operatorname{tr}_{\rm bit} M).
$$

No initial value or independence of that bit is required. This uses a larger register and a known extra data factor. Universality cuts both ways. The inverse rule has content for a fixed state, but the freedom to engineer the state is enough to encode any chosen operation.

## Is the inferred device allowed?

Suppose $G$ respects an additive conserved charge with register levels $f_l$ and data levels $e_i$. The unique maximizing ray must lie inside one register charge level $q$. To see this, reverse the sign of its components outside any single charge level. This leaves the register probability unchanged, because tracing over the data eliminates every cross term between distinct register charges. Uniqueness forces the sign change to preserve the ray.

Therefore the blank projection commutes with this charge. The recovered matrices $B_l=\langle l|Y$ obey

$$
(B_l)_{ij}\ne 0\quad\Longrightarrow\quad f_l-q+e_i=e_j.
$$

This is exactly the transfer law needed in the [stationary apparatus construction](StationaryMeter.md). In the explicit encoding with $q=0$, the transfer law is also sufficient for $G$ to commute with the total charge. The conclusion presumes access to independent stationary apparatus and all conserving couplings, with the indicated readout. A further exact constraint can change that verdict.

## What remains undecided

The projection is symmetric in $X,Y$. The factorization, the use of a register marginal, and the probability test do the work of selecting a side. Even with that selection, the involution $F$ swaps the two sides and **fixes every ground vector pointwise**. Nothing in these equations puts the universe on the selected side, orders the two sides, or invokes $F$. Access to the entire stationary density or the constraint is also stronger than access to one unknown vector in its support.

The encoding is related to a two-position instance of the history-state construction. Aharonov et al. give a circuit with an explicitly indexed clock in [Eq. 1](https://arxiv.org/pdf/quant-ph/0405098). The question here is which side and map can be inferred after erasing the register basis. The distinction between conditional inference and temporal interpretation is also central to [Leifer and Spekkens](https://arxiv.org/abs/1107.5849). No priority claim is intended.

## Evidence

| Lean files | Result |
| --- | --- |
| [Relation](formal/GroundRelation.lean), [inverse](formal/GroundInverse.lean), [rank](formal/GroundRank.lean), [state](formal/GroundState.lean) | Projection, reflection, exact inverse test, normalized density and Born probability |
| [Mass](formal/GroundMass.lean), [maximum](formal/GroundMaximum.lean), [register](formal/GroundRegister.lean), [choice](formal/GroundChoice.lean) | Squared residual, bound, equality cases, unique ray |
| [Channel](formal/GroundChannel.lean), [neutral bit](formal/GroundBit.lean), [recovery](formal/GroundRecovery.lean), [readout](formal/GroundReadout.lean) | Phase independence, completeness and exact partial trace |
| [Basis](formal/GroundBasis.lean), [rotation](formal/GroundRotate.lean), [charge](formal/GroundCharge.lean), [level](formal/GroundLevel.lean), [device](formal/GroundDevice.lean) | Arbitrary register rotations, charge necessity and sufficiency, admissible instrument and universal construction |

[Independent check](checks/ground_relation.py) diagonalizes register marginals after random rotations, decodes channels on arbitrary complex matrices and exercises the charge and failed-selection examples.
