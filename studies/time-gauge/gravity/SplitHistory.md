# A finite clock that works for every gravity input

For one fixed smooth lapse \(f\), choose the [finite ADM generator](SplitCap.md) \(A=A_j(f)\) on the occupation Hilbert space \(H\). All statements below use the same sequence of finite compressions extended by zero outside the selected sectors. We keep the entire exterior zero eigenspace. The clock and its measurement can be fixed before the initial vector is chosen.

## What is timed

An [orthogonal resolution](SplitDevice.md) \(A=\sum_i E_iP_i\) has finitely many distinct energies. Give clock label \(i\) the opposite energy \(-E_i\). The full [solution space](SplitHistoryState.lean) of the additive constraint is
\[
 \mathcal H_{\rm phys}=\{\chi\in\ell^2(\{1,\ldots,m\},H):
        (A-E_i)\chi_i=0\ \forall i\}.
\]
The linear map \(x\mapsto\chi(x)=(P_i x)_i\) is an isometric equivalence onto this space. Its inverse on solutions is \(\chi\mapsto\sum_i\chi_i\). The inner product is inherited from the joint Hilbert space. It is positive, including for arbitrary superpositions.

With the [time labels](SplitTimeFrame.md) and [weights](SplitThin.md), write
\(c_a(i)=\sqrt{p_a}\exp(-i E_i t_a)\)
in the conjugate clock. Contracting the clock index gives the [exact conditional vector](SplitHistoryRead.lean)
\[
 \sum_i c_a(i)\chi_i(x)=\sqrt{p_a}\,U(t_a)x,\qquad U(t)=e^{-itA}.
\]
For unit \(x\) every active label has probability \(p_a\). The positive rank-one effects sum to the identity. The construction needs no common period. At most \(2m^2+1\) active labels suffice, although the construction before selecting weights can be exponentially large and small energy gaps can make some times very long.

These probabilities are available from [invariant joint observables](SplitHistoryObservable.lean). Write \(\Pi\) for the [orthogonal kernel projection](SplitHistoryKernel.lean). Projecting the tensor product of a clock effect and a gravity test \(M\) on both sides gives an operator annihilated by the joint constraint on either side. Between encoded inputs \(x,y\) its matrix element is exactly
\[
 p_a\langle U(t_a)x,MU(t_a)y\rangle.
\]
This is invariance under the **single chosen** joint generator.

## What a comparison can recover

Choose an offset \(s\) and include both time families \(t_a\) and \(t_a+s\), each at half weight, in [one measurement](SplitHistoryPair.lean). Call the family index \(b\) and retain \(a\). The two values of \(b\) have equal prior probability. An observer knows the preparation \(x\) and the label \(a\), and tries to infer the hidden \(b\) from the gravity subsystem. With the same test on both branches, project onto \(U(t_a)x\). Guess the first family on a yes, the second on a no.

The [branch probabilities](SplitHistoryLabel.lean) give the following exact [success probability](SplitHistoryComparison.lean), summed over **every** outcome,
\[
 S_j(s)=1-\tfrac12|\langle x,U_j(s)x\rangle|^2.
\]
The common \(t_a\) cancels by unitarity. Without \(a\) the two density matrices coincide. [Summing the projected matrix elements](SplitHistoryErase.lean) for any label-independent test \(M\) gives \(\sum_i\langle P_i x, M P_i y\rangle\) in either time family. For equal priors a fixed test thus has chance accuracy.

With \(s_j=N_j^{27/2}/32\) and fixed unit \(x\),
\[
 S_j(t/s_j)\ \longrightarrow\ 1-\tfrac12 e^{-V(f)t^2}.
\]
For nonzero lapse and \(t\ne0\) this lies strictly between one half and one. [An explicit instance](SplitHistory.lean) uses the empty occupation state. The [interval average](SplitHistoryAverage.lean) tends to one on any intervals with lengths times \(s_j\) tending to infinity. This is an average over offsets. It allows exceptional offsets and does not prove convergence for each fixed nonzero offset.

## How this fits the probability obstruction

For \(f\ne0\) and fixed unit \(x\), the [energy participation ratio](SplitHistorySize.lean) \(1/\sum_i\|P_i x\|^4\) diverges. The number of **occupied** energies must grow. Each outcome has \(p_a\le 1/m\). Even the [total weight](SplitHistoryWindow.lean) in \(|s_j(t_a-b_j)|\le C\) vanishes for every fixed finite \(C\) and arbitrary moving centers \(b_j\). This follows by applying [marginal escape](SplitClock.md) to \(U_j(-b_j)x\) and the compact Gaussian lower bound to return amplitudes across the window.

The comparison uses a different detector for each retained label and cutoff. It avoids choosing a rare clock event. It does assume a known state, an engineered opposite spectrum and a calibrated family of tests. The offset is a measurement setting. Its absolute calibration remains an input. No autonomous clock preparation, sequence of two recorded interventions, complexity bound on control, or invariance under changing the full gravitational slicing follows from this construction. See [the literature boundary](SplitClockSources.md).
