# Which clock does the gravitational field meter read?

The [single-record decoder](GowdyVolumeUVFieldRecord.md) works at a sharp log area $b$ on every input in the balanced sector. Put the clock coordinate back into the Hilbert space and ask whether the field now supplies a new time observable.

## A sharp clock already in the representation

Write $\mathcal H$ for the signed scale momentum and nonconstant polarization states. Work first on the kinematical history space $\mathcal K=L^2(\mathbb R,db;\mathcal H)$. At site $n$ let
$$
 (M_n X)(b)=U_n(b)X(b),\qquad
 F(b)=1/(1+e^{-2b}).
$$
Here $U_n(b)$ represents the same function of the original unscaled metric mode at each slice. In scaled coordinates it contains $e^{-b}$. The [mean of the symmetric parts](GowdyVolumeUVFieldMeter.lean) converges strongly to the multiplication operator $C=F(b)I$.

There is a stronger probability statement. Apply the actual joint binary instrument from the [finite experiment](GowdyVolumeUVField.md) to $M_n$ on $\mathcal K$. The [branch calculation](GowdyVolumeUVFieldBranchBase.lean) and [disintegration](GowdyVolumeUVFieldBranch.lean) show that the record measure is the integral over $b$ of the slice laws for the unnormalized fibres $X(b)$. The [decoded output](GowdyVolumeUVFieldReadout.lean) has exactly the law
$$
 P_X(\mathrm{decoder}\in S)
 =\int_S\|X(b)\|^2\,db
 =\|P_S X\|^2,\qquad (P_S X)(b)=1_S(b)X(b).
$$
This holds for every Borel set $S$, including for entangled histories. For sets of Lebesgue-null boundary the [finite decisions](GowdyVolumeUVFieldDecision.lean) based on membership of the current estimate in $S$ stabilize almost surely. Their [effects converge strongly](GowdyVolumeUVFieldSharp.lean) to $P_S$. This describes probabilities and effects. It places no requirement on the state after a measurement.

## The operator obstruction

Each $P_S$ commutes with every $M_n$. Conversely, if a bounded operator $T$ commutes with every $M_n$, then
$$
 P_{TX}(A)\le\|T\|^2P_X(A)
$$
for every record event $A$. For finite prefixes this follows by moving $T$ through the branches. For the complete record, the [difference of these two measures](GowdyBinaryOrder.lean) is shown to be positive by extending the consistent nonnegative differences of the prefix weights. Using the decoded event for $S$ and its complement gives $TP_S=P_ST$ for **all** Borel $S$.

Thus $P_S$ belongs both to the commutant and the bicommutant of the gates, the [explicit content](GowdyVolumeUVFieldCenter.lean) of centrality in their generated von Neumann algebra. Arbitrary changes of the clock coordinate cannot act independently while leaving this represented field family fixed. The result is relative to the specified observables. The full algebra of bounded operators on histories contains transformations which do change the clock.

## Imposing the constraint

For any jointly continuous unitary propagation $D$, the history transformation is
$$
 (W_t X)(b)=D(b-t,b)X(b-t).
$$
The checked [gauge test](GowdyVolumeUVFieldGauge.lean) gives
$$
 W_t C X=CW_t X\quad\Longleftrightarrow\quad t=0\;\text{or}\;X=0 .
$$
In fact $W_tP_SW_t^{-1}=P_{S+t}$. A fixed reference reading $a$ does allow a [relational observable](GowdyHistoryObservable.lean) by transporting the mean from $a$ to each slice. The transported operators commute with $W_t$ and descend through group averaging. Their limit on the physical quotient is $F(a)I$, and the decoder at that reference returns $a$ almost surely.

So the detector identifies a geometric coordinate even with arbitrary preparation. Its calibration alone supplies neither a new Dirac observable with a state-dependent reading nor a derivation of time from correlations. The proof would work for identity propagation. Deciding which instantaneous field observables survive **actual** gravitational propagation is a separate dynamical question.
