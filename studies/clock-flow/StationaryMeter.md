# Which operations can a stationary apparatus implement?

[Study 26](README.md) · [What the stationary pair selects](StaticChoice.md) · [One-site energy cost](WriteEnergy.md) · [Two-register signal](SwapCurrent.md)

**Fix a finite system, an additive energy and access to all conserving couplings with finite stationary apparatus. Then a finite matrix test gives precisely the available instruments.** In particular, the available measurements are exactly the ones whose effects commute with system energy. The proof works with real labels on a basis. It needs no group of time translations. The equipment assumptions and the distinction between a supplied input and a reported output remain.

## What a laboratory is allowed to bring

1. A system with a specified energy eigenbasis and energies $E_i$, possibly degenerate. It can be supplied in an arbitrary input state $M$.
2. An independent apparatus with any finite set of energies $f_l$. Its initial state commutes with its energy. It may be a pure eigenstate. It need not be thermal and can supply energy. There is no fixed limit on apparatus dimension or energy range.
3. Any unitary $U$ conserving the additive total energy on **all** states. Read one commuting projective pointer coarsened to outcomes $s$, and discard the apparatus. In an energy basis on each side the input apparatus state is diagonal with weights $q_l$ and the readout is a label function. The two bases can differ within degenerate blocks.

These rules describe compatibility. They do not show that a specific closed universe contains independent blank apparatus, supports a desired coupling, or ever uses it. Choosing a system and an additive energy law already goes beyond [one stationary pair](StaticChoice.md).

## Exact test for an instrument

An instrument records an outcome and returns a state that can depend on it. Let $D_s$ be the Choi matrix for the unnormalized branch, indexed by input-output pairs. Our convention is

$$
\Phi_s(M)_{ab}=\sum_{ij}(D_s)_{ia,jb}M_{ij}.
$$

For nonempty finite system and outcome sets, the instrument is implementable exactly when

$$
D_s\succeq0,\qquad \sum_{s,a}(D_s)_{ia,ja}=\delta_{ij},\qquad
(D_s)_{ia,jb}\ne0\ \Longrightarrow\ E_i-E_a=E_j-E_b.
$$

The last condition applies to **each** recorded branch. Checking only the map after the record is discarded can give a false positive. For instance, use a fair coin to prepare either of the two opposite coherent states $(|0\rangle\pm|1\rangle)/\sqrt2$. The average output is maximally mixed and the branches still fail for a nondegenerate qubit.

**Necessity.** Resolve each input and output apparatus energy basis label. The Kraus operators are

$$
K_{ml}(a,i)=\sqrt{q_l}\,U_{ma,li}.
$$

Each has a single energy transfer $E_i-E_a=f_m-f_l$ on all nonzero entries. Summing their outer products by readout gives the stated support and positivity. Unitarity and $\sum_l q_l=1$ give normalization. The selected partial trace on $U(\operatorname{diag}q\otimes M)U^\dagger$ indeed gives $\Phi_s(M)$.

**Sufficiency.** Factor each positive $D_s$ as a Gram matrix. Split every vector into parts supported on one value $c$ of the energy transfer. The cross terms discarded by this splitting were already zero in the matrix sum. Reshape each part into a Kraus operator $K_l$ carrying its outcome and transfer $c_l$. The equations give $\sum_l K_l^\dagger K_l=I$ and $c_l+E_a=E_i$ whenever $K_l(a,i)\ne0$.

Add an orthogonal blank register label of energy zero to the labels $l$ of energy $c_l$. A common energy shift of the apparatus can make all these energies nonnegative. Define

$$
X\psi=|\mathrm{blank}\rangle\otimes\psi,\qquad
Y\psi=\sum_l |l\rangle\otimes K_l\psi,\qquad
U=I-(X-Y)(X-Y)^\dagger.
$$

The maps $X,Y$ are isometries into orthogonal ranges, intertwining the system energy with the same joint energy. Thus $U$ conserves energy, takes $X$ to $Y$, takes $Y$ to $X$, and fixes the orthogonal complement of their spans. It is a Hermitian unitary with $U^2=I$. The blank never appears in the output from a blank input. Its readout label may be chosen arbitrarily.

This is a direct finite proof of the symmetric dilation principle. See [Gour and Spekkens, §II B](https://arxiv.org/pdf/0711.0043#page=9) and [Lemma 2 for number shifts](https://arxiv.org/pdf/0711.0043#page=13). The implementation here includes arbitrary real energies, degeneracies and resolved outcomes. The finite construction need not minimize the number of apparatus levels.

## What can be read?

The effect $F_s$ is defined by $\operatorname{tr}\Phi_s(M)=\operatorname{tr}(M F_s)$. Its entry $ji$ is $\sum_a (D_s)_{ia,ja}$. Hence it vanishes unless $E_i=E_j$. Conversely, given positive effects summing to identity and commuting with energy, the instrument

$$
\Phi_s(M)=\operatorname{tr}(M F_s)|k\rangle\langle k|
$$

for one fixed energy label $k$ passes the test. That construction consumes the input. For commuting binary sharp tests we also check the Lüders instrument. For **any** permitted instrument, every branch separately maps a stationary input to a stationary unnormalized output. It can still change populations and correlations.

The assumption of a stationary apparatus is important to the effect argument. There are stronger restrictions for exact sharp readings with a commuting pointer even when the apparatus has coherence. See [Kuramochi and Tajima, Theorem 1](https://arxiv.org/pdf/2208.13494#page=2). An effect test for the whole Hilbert space is also different from implementing prescribed probabilities only on selected inputs.

## What does that settle about current?

If the first sharp projector $P$ is accessible on one system, $PHQ=HPQ=0$ for every $Q$ orthogonal to it. **All such currents vanish.** The [six-setting theorem](SharpCurrent.md) is a mathematical test of a universal channel hypothesis. Invoking those local measurements as free experiments in the present apparatus model would be inconsistent.

Now supply two records and allow a **joint** conserving coupling. The [phase-dependent swaps](SwapCurrent.md#two-measurements-of-the-triangle) preserve the common total energy. Their two spectral projections therefore have actual instruments in the class above. The difference of outcome probabilities equals the swap expectation. The two tests recover an oriented signal using no external phase reference. The two labeled records and their correlations are additional physical inputs.

None of this says why the interaction happens. In particular the implementing unitary itself exchanges the two subspaces in both directions. Deciding to supply the blank subspace singles out one side of that exchange. The question of occurrence remains even if every compatible matrix is available.

## Verification

* [Energy support and vanishing current](formal/MeterCharge.lean), [reflection](formal/MeterReflection.lean) and [blank and output embeddings](formal/MeterOutput.lean).
* [Choi convention and branch sums](formal/MeterChoi.lean), [splitting by transfer](formal/MeterModes.lean), [mixed apparatus](formal/MeterReady.lean), [complete equivalence](formal/MeterTheorem.lean) and [physical partial trace](formal/MeterReadout.lean).
* [Effect classification](formal/MeterEffect.lean) and [binary instruments including the two swaps](formal/MeterBinary.lean).
* [Numerical implementation](checks/energy_meter.py) generates conserving apparatus with degeneracies, constructs the Choi matrices, independently factors their blocks, builds a new pure-blank reflection and compares each branch on stationary and general inputs.

The formalization uses the displayed eigenbasis coordinates and a supplied product input for each use. Choosing simultaneous bases within degeneracies and interpreting unitary couplings as available physical operations are outside the Lean derivation.
