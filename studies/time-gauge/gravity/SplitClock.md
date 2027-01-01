# What entangling a clock can and cannot retain

For one smooth nonzero lapse \(f\), the [ADM normal](SplitADM.md) has fluctuation scale \(s_j=N_j^{27/2}/32\). The question here is whether allowing a clock of arbitrary size and energy range changes the [weak escape result](SplitEscape.md). There is a sharp distinction between retaining the state in the gravity subsystem and retaining it in joint correlations.

## A restriction on every normalizable clock

Let \(H\) be a complex Hilbert completion of the gravity polynomials with their specified Gram product. A joint vector can be given by an arbitrary square-summable family \(\chi_{j,i}\in H\) in a clock basis \(i\in I_j\). The index set may be infinite and change at each cutoff. Suppose \(\sum_i\|\chi_{j,i}\|^2\le1\). Its [slice map](SplitSlice.md) into the conjugate clock has coordinates
\[
 (T_j w)_i=\langle\chi_{j,i},w\rangle.
\]
For a unit vector \(w\), \(\|T_j w\|^2\) is the gravity probability of \(w\) with the clock ignored.

Consider a single constraint \(A_j+P_j\), acting on separate factors. \(A_j\) may be either the polynomial Wick normal or its [finite compression](SplitCap.md). Denote the polynomial inclusion by \(J\). Require the following equation on every polynomial \(u\)
\[
 T_j J A_j u-L_j u=T^{\rm err}_j Ju,\quad
 \langle L_j u,T_j Jv\rangle=\langle T_j Ju,L_j v\rangle.
\]
Here \(L_j u\) is the negative conjugate clock action on \(T_j Ju\). Only symmetry on that range is used. \(T^{\rm err}_j\) comes from a joint residual vector of norm \(o(s_j)\). Exact stationary states have zero residual. The assumptions do not require a bound on the clock energy or the number of occupied clock states.

**Conclusion.** For every \(w_j\to w\) in norm, \(\|T_j w_j\|\to0\). The [joint theorems](SplitClockJoint.lean) apply to all such states. A [more general version](SplitClockConstraint.lean) only needs a bound on the slice residual. For any clock event represented by an effect between zero and the identity, its joint probability with \(w_j\) is bounded above by \(\|T_jw_j\|^2\). If the conditional probability of that target stays above a fixed positive threshold, the event itself becomes [rare](SplitClockReadout.lean). Combining many readings into one event does not remove this bound.

## Why entanglement does not evade it

A sum of pointwise bounds on individual clock components would fail when their number grows. Instead, [symmetry cancels the clock generator](SplitClockWard.lean) in the two tested matrix elements. With \(B_j=A_j/s_j\), on any two moving polynomial tests whose embedded norms remain bounded,
\[
 \langle T_j JB_j u_j,T_j Jv_j\rangle-
 \langle T_j Ju_j,T_j JB_j v_j\rangle\longrightarrow0.
\]

Test this identity against successive Hermite polynomials of \(B_j\) on a single fixed polynomial. The [recurrence](SplitClockTest.lean) involves the squared slice norms after normalization and coherences two degrees apart. The Hermite Gram limits give an eventual [trace bound](SplitClockTrace.lean) on each finite prefix, uniform in its length. A [dyadic summation](SplitTrace.md) forces the degree-zero norm to vanish. Contraction and density give the [full conclusion](SplitClockMarginal.lean).

The theorem concerns the prescribed kinematical inner product and one additive constraint. It leaves open other gravitational representations, nonnormalizable states with a separate physical inner product, or interactions that change the scaled equation. The [finite construction](SplitHistory.md) exhibits exactly what can survive in the correlations.
