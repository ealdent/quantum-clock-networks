# An observer built from four modes of the same ray

**A constructive yes for specified states with uncertain gain.** Two internal dilaton samples and a four-dimensional material memory suffice to distinguish clock dephasing from a particular coherent packet using one existing bit. We get an exact optimum for a restricted apparatus, an example with a literal projection onto clock bins, and a sharp threshold for a whole class of uncalibrated sources. There are also sharp reasons this can fail.

This study uses the [unbounded clock with normalizable packets](../geometry/README.md), not the generalized single-gain sector. It is a finite matter truncation of the proposed Jackiw–Teitelboim (JT) model. The clock and gain remain continuous. No pure preparation of the observer, absolute clock zero in the memory, trigger or duration is part of the construction.

## 1. Put the detector in the source of the gravitational constraint

Use the [interior comparison](../geometry/README.md)
$$
F=4[\Phi(3/4)-\Phi(1/4)]=G+C_R-C_L+\int_0^1 W(q)T(q)dq .
$$
Both samples may have smooth profiles as described there. Choose four disjoint compact mode intervals strictly inside the region where $W(q)=-2q$. They can all be bounded away from both endpoints and the sample supports. In $\xi=\log q$ take four translations of a common real two-function profile $(f,h)$, smooth with compact support, with amplitudes $(Q_j,P_j)$. The truncated scalar is the sum of the four profiles $f_j Q_j+h_j P_j$. This logarithm is a position label for the modes. Their ordering does not encode events.

Here are details ensuring the **memory itself gravitates**. In the restricted classical scalar one-form $\int \partial_q\phi\,\delta\phi\,dq$, the symplectic coefficient of each pair is proportional to $\int (\dot f h-\dot h f)d\xi$. Dots here mean derivatives in $\xi$. Choose $h=\dot f$ for a nonconstant bump $f$ so the coefficient is nonzero by integration by parts. Adjust sign and scale for canonical normalization. The four copies are independent since they have disjoint supports. The weighted stress from each copy is
$$
-2\int (\dot f Q_j+\dot h P_j)^2\,d\xi .
$$
The positive quadratic form inside the minus sign is the same for every copy. Its cross coefficient vanishes by integration by parts and the remaining terms are strictly positive. An identical canonical squeeze on each pair makes the two diagonal coefficients equal. Quantizing these finite canonical pairs gives
$$
N=-\nu\sum_{j=1}^4(n_j+1/2),\qquad \nu>0 .
$$
Use symmetric ordering. Subtracting a vacuum constant would only shift calibration. This computation is on the restricted symplectic subspace. It does not assert that the continuum stress operator preserves this subspace or that its omitted modes are physically empty. Omitted modes and tip degrees of freedom are outside the truncation.

Restrict to one total quantum in these four modes. Every distribution over the four labels is allowed. Identify the four-dimensional space with two bits $R,B$ by a fixed labeling of the modes. The contribution to $F$ is exactly $-3\nu$ on this space, including coherent superpositions. Hence $F=G+\text{constant}$ here. This identity allows a detector with access to both interior dilaton samples to test the conjugate variable without reading a corner or a tip directly. Such access is an assumption about an extended observer. A device seeing only one matter current or only clock-diagonal effects has no such capability.

Allowed comparisons are unitaries decomposable over $F$, acting within this multiplicity of four. They conserve the gain, the total occupation and the weighted source term. They can change the source profile elsewhere. The constrained gravitational profile always follows the same operator relation to matter. No new independent clock or additional register stores the answer. Arbitrary control within that multiplicity, and access to spectral functions of $F$, are idealized. The bare action alone does not provide a mechanism for activating the apparatus.

## 2. The precise measurement task

Take equal prior probabilities. The candidate states are $\rho$ and $\mathcal D(\rho)$, with $\mathcal D$ a specified measurement of the **geometric** reading $S$ with outcome ignored. The same report effect is used on either. The alternatives are static specifications. A controlled comparison $U(F)$ means the statement about a yes answer is represented by
$$
E=U(F)^\dagger(|0\rangle\langle0|_R\otimes I_B)U(F).
$$
Equivalently use the bare bit in the two states conjugated by $U$. These are two descriptions of one set of joint probabilities. There is no postulated event ordering. In the latter description the collapse operators must be conjugated too. Comparing the bare bit with a collapse that acts on the clock alone **in that latter frame** gives no signal. It would describe a different experiment. The theory has to identify which observable is physically monitored relative to the observer's interactions.

Start the calculation with arbitrary old correlations. For each candidate $i=0,1$ let $M_i(x)$ be its positive four-by-four memory density at $F=x$ including the probability density of $x$, with respect to any common dominating measure. Write $H(x)=M_0(x)-M_1(x)$ and order its four eigenvalues from largest to smallest. Then
$$
\boxed{P_*=\frac12+\frac12\int [\lambda_1(H(x))+\lambda_2(H(x))]\,dx .}
$$
Here $dx$ denotes the selected measure. At each $x$ a yes projector has rank two. In an eigenbasis its diagonal belongs to $[0,1]^4$ and sums to two. Thus the two largest eigenvalues bound its score and the corresponding subspace attains it. Measurable bases can be chosen by ordering finite spectral projections and applying Gram–Schmidt to the first independent projected coordinate vectors, including ties. This proves simultaneous attainability. The formula also shows that the answer is chance exactly when $H(x)$ is scalar almost everywhere. Subtract half the trace from the top-two sum. The difference is nonnegative, zero only for four equal eigenvalues, and the integrated trace is zero.

## 3. What an old, mixed memory buys

For a transparent specialization let the conditional memory in each hypothesis be the same state
$$
\tau_\eta=(I+\eta Z_R Z_B)/4,\qquad 0\le\eta<1 .
$$
The two bits are individually maximally mixed. The four probabilities are $(1+\eta,1-\eta,1-\eta,1+\eta)/4$, all positive. The parity bias $\eta$ is a real resource. The benchmark assumes independence from the clock packet. The general formula above does not. Let $P,Q$ be the two probability laws of $F$ and $\mathrm{TV}(P,Q)=\frac12\int|p-q|$ their total variation distance. Then
$$
\boxed{P_*=\frac12+\frac{\eta}{2}\,\mathrm{TV}(P,Q).}
$$
Where $p>q$ accept the two equal-bit labels, and where $p<q$ accept the unequal ones. A reversible permutation routes the chosen parity into the designated bit while preserving the other bit. This proves both achievability and the upper bound. With an independent completely mixed memory, even disjoint field distributions give **no information in this bit**. An unrestricted observer allowed to simply read and classify $F$ would achieve $(1+\mathrm{TV})/2$. Charging for storage matters.

An arbitrary real function $z(x)\in[-1,1]$ is also allowed as a response. Use the binary pointer
$$
A_z=z(F)Z_RZ_B+\sqrt{1-z(F)^2}\,X_R .
$$
It squares to identity by anticommutation and has trace zero in each block. Its yes effect is $(I+A_z)/2$, and the mean is $\eta\int z\,dP$ in the product benchmark. This realizes smooth and clipped tests without an extra random bit. For the sign choice the comparison uses only parity. If the candidate conditional memory densities are imperfect, a trace distance at most $\epsilon$ in each complete candidate reduces any guaranteed success by at most $\epsilon$.

## 4. Two examples with different notions of collapse

**A literal projection on geometric bins.** Let $f(s)$ be a normalized smooth packet of support strictly within one interval of width $d>0$. Superpose it with its translate $f(s-d)$ with equal real amplitudes. The translated packet is in the next bin. Compare that superposition with the equally weighted mixture obtained by projecting onto bins and ignoring which. The rest of the state is $\tau_\eta$. One may translate both packets and the bins by an arbitrary common offset.

Use calibrated gain $g=F-\mathrm{constant}$. Write $p(g)$ for the gain distribution of $f$. The two gain densities are
$$
p(g)[1+\cos(gd/\hbar)],\qquad p(g).
$$
The phase $gd/\hbar$ modulo $2\pi$ under $p$ is uniform. Each nonzero Fourier coefficient is the overlap with a nonzero integer translate of $f$, which vanishes by disjoint support. Thus the total variation distance is $1/\pi$. One existing bit has optimum
$$
P_*=\tfrac12+\eta/(2\pi).
$$
For $\eta=1/2$ this is **57.96%**. Smooth support away from cuts avoids an infinite gain second moment. This is a true projective collapse comparison. The phase reference is specified by the coherent source. Averaging an entirely unknown relative phase would give the same mixture under both hypotheses.

For $n$ disjoint equally spaced packet components with equal amplitudes, the density ratio becomes $n^{-1}|\sum_{j=0}^{n-1}e^{ijgd/\hbar}|^2$. Away from phase zero this tends to zero. Its minimum with one is bounded by one, so dominated convergence gives $\mathrm{TV}\to1$. The one-bit ceiling tends to $(1+\eta)/2$. These are alternatives in a wavefunction. No sequence of $n$ measurements is assumed.

**Finite-resolution two-answer measurement.** For a positive gain scale $\kappa$ take the scalar operators $\cos(\kappa S/\hbar)$ and $\sin(\kappa S/\hbar)$. Their summed channel is the equal mixture of gain shifts by $\pm\kappa$. It kills the clock coherence at separation $\pi\hbar/(2\kappa)$ and saturates the [gain cost](../gain/README.md). It does not resolve all real readings. Take a smooth gain wavepacket supported in a band of radius strictly smaller than $\kappa/2$. The shifted supports miss the entire band. With $\eta=1/2$ the optimal existing bit succeeds **75%** of the time. Equal priors and the support promise are doing work. The memory distribution is $(3/8,1/8,1/8,3/8)$. There is no completely reliable memory value.

Both examples concern a decision in a single instance given calibrated alternatives. Verifying those probabilities experimentally would require equivalent samples. Neither establishes that the observed disturbance was caused by a fundamental collapse law.

## 5. A sharp threshold with unknown sources

Let $x$ be $F$ relative to a calibrated center. The coherent candidate can have **any** density $P$ with $\mathbb E_P x^2\le V$, $0<V<\infty$. The disturbed candidate may be any $Q*\mu$, where $Q$ independently ranges over that same allowed class. Here $\mu$ is a known symmetric kick law with finite second moment $v>0$. This includes the two-shift and Gaussian examples. Use a known parity bias $\eta>0$ as in §3. A uniform gap means positive excess success for one fixed test, bounded away from zero over the two classes.

**Theorem.** A uniform gap is possible exactly when $V<v$. This threshold concerns the closed apparatus above. In fact the negative result holds even for unrestricted tests when the whole packet class is allowed.

For sufficiency choose a squared clipping radius $B>0$, set $m_B(x)=\min(x^2,B)$ and $z=1-2m_B/B$. For every $x,k$,
$$
\frac{m_B(x+k)+m_B(x-k)}2\ge\min(k^2,B/2).
$$
Without clipping the left side is $x^2+k^2$. If either term clips the sum is at least $B$. The disturbed mean of $m_B$ is therefore at least $L_B=\mathbb E_\mu\min(k^2,B/2)$, independent of the unknown base packet. The undisturbed mean is at most $V$. Since $L_B$ increases to $v$, a finite $B$ works, and
$$
P_{\rm success}\ge\frac12+\frac{\eta}{2B}(L_B-V).
$$
For shifts $\pm\kappa$ take $B=2\kappa^2$. For example $V\le\kappa^2/4$, $\eta=1/2$ gives a uniform guarantee of $19/32$. This is a lower bound, not the optimal value for every class.

For necessity choose a normalizable packet with zero mean and second moment $e$ as small as desired. Its dephased state has second moment $v+e$. If $V>v$, the disturbed state itself belongs to the undisturbed class for sufficiently small $e$. If $V=v$, use the convex mixture with weight $1-e/v$ on the disturbed state and the remaining weight on the original. Its second moment is exactly $v$ and its trace distance from the disturbed state is at most $e/v$. No fixed positive gap survives. The argument uses mixed states and an upper bound as the only restriction on the undisturbed source. A guarantee of purity or a known wavefunction changes the problem.

**If the same unknown source must be used in both hypotheses**, every finite $V$ instead suffices for some uniform advantage. Take $z(x)=\cos(tx)$. Its coherent mean is at least $1-t^2V/2$ and the kick multiplies it by $d(t)=\mathbb E_\mu\cos(tk)$. For sufficiently small nonzero $t$, $d(t)<1$ since $v>0$. Thus the excess success is at least $\eta[1-d(t)]\,(1-t^2V/2)/4>0$. This is a paired comparison. It gives no way to identify collapse from an arbitrary unknown final state.

## 6. What has actually been checked?

[Detector.lean](Detector.lean) verifies the mixed marginal, involution, rank-balanced bound, optimum and finite aggregation, the pointwise clipped inequality, the success implication and mixture identity. [check.py](check.py) checks the finite subspace probabilities, interior response, and clipped tests in exact arithmetic. The scalar-mode construction, operator reduction, Fourier argument and limiting proof are written arguments.

The matter quanta are internal to the JT truncation. The permission to compare two relationally specified pieces of the dilaton and to implement a reversible function of the comparison is a substantive extra assumption. Using a common spectral readout proves that a joint observable with these properties exists in that model. It supplies no activation event, no derivation of the interaction from a free scalar action and no explanation of why an observer would remember one outcome. Without specifying an instrument at all, dephasing a disjoint system can never change the marginal of an untouched memory.
