# Two records and one question can leave exactly the same quantum state

[Study 26](README.md) · [Two-clock model](Shifts.md) · [Binary comparison](Compare.md) · [Proof inventory](lean.tsv)

The resident sees two different answers to the same question. The claimed transition predicts the disagreement with certainty. Leaving out the operation in the claimed circuit predicts agreement with certainty. Even so, a **single** question with two labels can give exactly the same final system and record state as the claimed transition. This includes every coherence between the labels.

## The two accounts

Let $P$ be a sharp yes/no question, $P_1=P$, $P_0=I-P$, $R$ a density, and $U$ unitary.

* The transition account asks $P$, uses $U$, then asks $P$ again. The matrix for answers $a,b$ is $K_{ab}=P_b U P_a$.
* The static account associates one sharp reading $b$ with the two labels $(1-b,b)$. The matrix is $L_{ab}=\mathbf 1_{a\ne b} P_b$. It needs no intervening operation.

Keep the quantum registers. For any family $K$ the $(ab,cd)$ block of its full record state is $K_{ab}R K_{cd}^\dagger$. This specifies what any joint inspection could reveal, including interference measurements. If the reader and the state commute with the charges, the static record is stationary for those same charges with neutral record registers.

## Exact equivalence

Write $m$ for the disagreement probability in the transition account. **If $URU^\dagger=R$, the two full record states on the same input are equal if and only if $m=1$.** The first question may disturb $R$. More generally the same equivalence holds with $URU^\dagger$ as the static input when the operation changes the density.

To see why, put $Q=U^\dagger P U$. The [one-effect formula](Repeat.md#what-survives-without-the-proposed-sequence) gives
$$
 1-m=\operatorname{tr}\bigl(R(P-(I-Q))^2\bigr).
$$
When this vanishes, positivity forces $(P-(I-Q))R=0$. Hence $UPR=(I-P)UR$ and $U(I-P)R=PUR$. It follows that $K_{ab}R=L_{ab}UR$. Taking adjoints as well gives
$$
 K_{ab}R K_{cd}^\dagger=L_{ab}(URU^\dagger)L_{cd}^\dagger .
$$
The reverse implication follows by inspecting the two labels. Every static pair disagrees.

In the [half-period example](Shifts.md#the-half-period-example) the result applies to both the basis input and the equal mixture. The static description uses the **same** source and the **same** final sharp question. What changes is the meaning of the first label. In the transition account it reports a distinct contact. In the static account it is a function of a coexisting record.

### Include a classical command

Let $s$ be a bit specifying whether to insert $U$ or leave the slot empty. The static account reads $b$ and assigns $a=b\mathbin{\mathrm{xor}}s$. This is a single decoding rule. All of its branch projections commute with $P$. For each classical command the complete record states agree. They also agree if the classical command is retained with any probability distribution. The result is per input $R$ satisfying the theorem. It does not claim calibration on arbitrary fresh states.

The static rule has access to the command when assigning $a$. A requirement that the first answer has already been made and sealed against that choice would exclude the rule. Treating the two labels as evidence for that requirement would assume the issue under study. The theorem for a classical command by itself says nothing about a superposition of commands.

## Approximate equivalence with an undisturbed first reading

Assume also $PR=RP$, equivalent to preservation by the unread first measurement. For **any** effect $T$ on the remaining system and both records the difference in acceptance probabilities satisfies
$$
 \left|\operatorname{tr}(T\rho_K)-\operatorname{tr}(T\rho_L)\right|\le\sqrt{1-m}.
$$
Here $\rho_K,\rho_L$ are the two full record states on $R$. The proof keeps the phase information in the second reading.

Indeed the first recorded bit separates the output into two blocks. Within each block both models use the same isometry that copies the second answer. Pulling $T$ back through that isometry gives a valid test for each first label. The two ensembles entering the isometry have the same total state $R$. The reader with projections $P_{1-a}$ recovers the static label perfectly and the proposed label with error $1-m$. Apply the [two-account inequality](Compare.md) with one error zero. The lower bound on the best possible distinguishing gap is $1-m$ just by checking equality of the labels.

## What remains undecided

The same complete **output** does not imply identical behavior under a different intervention. In particular the theorem does not supply a static procedure that works with an unknown replacement operation in an independently accessible slot. It shows how far even a certain relative signal falls short of establishing a unique origin for the observed records.

* [Unchanged input](formal/TwinInput.lean), [reader errors](formal/TwinError.lean), [second record](formal/TwinDisplay.lean), [all blocks](formal/TwinBlocks.lean), [exact reconstruction](formal/TwinSame.lean), [stability](formal/TwinTrace.lean) and [recovery](formal/TwinRestore.lean).
* [Classical command](formal/TwinChoice.lean), [probability](formal/TwinWeight.lean), [complementarity on occupied states](formal/TwinOpposite.lean), [general equivalence](formal/TwinOccupied.lean) and [both clock inputs](formal/TwinClocks.lean).
* [Numerical check](checks/twin_records.py) compares full complex matrices. It also finds equality in the square-root bound at 101 angles for a maximally mixed qubit.
