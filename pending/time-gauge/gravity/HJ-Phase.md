# A gravitational state order by order, without a dust clock

Can the local quantum equations admit anything once the polynomial kernel is zero? For the [Lorentzian normal](LORENTZIAN.md) there is a constructive answer in a larger **formal** space. Take positive cosmological constant, a massless scalar with zero self-interaction and no reference dust. Retain arbitrary spatial dependence in both the metric and the scalar. The scalar need never be monotone and its value is never used as a clock.

## What is being expanded

In \(16\pi G=\hbar=1\) and the normalized spatial integral, write
\(U_N=\int N\sqrt q[-R+\tfrac12q^{ij}\partial_i\phi\partial_j\phi]\).
Give that term a coefficient \(\varepsilon\). The physical coefficient is one. Keep \(2\Lambda V_N\) and the kinetic operator fixed. The real symmetric contraction \(\Gamma_N(a,b)\) pairs the two functional gradients with the inverse kinetic tensor. Seek
\[
 S=\sum_{j\ge0}\varepsilon^j S_j
   =cV+\sum_{n\ge0}\varepsilon^{n+1}s_n,\qquad
 c=\pm4\sqrt{\Lambda/3}.
\]
Here \(V=V_1\). Every \(S_j\) is a real integrated local functional on the full smooth configuration space. [HJSpace](HJSpace.lean) ensures all operations respect equality as functions. The formal constraints are
\[
 \delta_X S_j=0,\qquad
 \sum_{i+\ell=j}\Gamma_N(S_i,S_\ell)
       +2\Lambda V_N\,\mathbf 1_{j=0}+U_N\,\mathbf 1_{j=1}=0
\]
for every spatial vector \(X\), smooth lapse \(N\) and order \(j\).

## Why a single recursion solves every lapse

Let \(E\) dilate only the metric, \(A_N=2c\Gamma_N(V,-)\),
\(R_0(N)=U_N\) and \(R_{n+1}(N)=\sum_{i+j=n}\Gamma_N(s_i,s_j)\).
The leading pairing is \(-3V_N/8\). The identities
\(A_1=-c E/2\) and \(E R_n(N)=w_nR_n(N)\), \(w_n=1/2-n\),
give the only possible answer of that weight,
\[
             s_n=\frac{2R_n(1)}{c\,w_n},\qquad s_0=4U_1/c.
\]
The decisive check is \(A_N R_n(M)=A_M R_n(N)\). In [HJClosed](HJClosed.lean) this follows by induction. The cyclic identity for three contractions cancels the cubic terms. When \(U\) appears, the antisymmetric remainder is a spatial derivative of a lower coefficient, which vanishes. Taking \(M=1\) now gives \(A_Ns_n=-R_n(N)\) for arbitrary \(N\).
[HJRecursion](HJRecursion.lean) proves uniqueness within these weights and [HJPhase](HJPhase.lean) instantiates the equations. Other weights or nonlocal homogeneous solutions are outside this uniqueness statement.

## What makes the quantum step exact here

The [mixed derivative prescription](HJ-waves.md) drops same-factor contact derivatives. Its product rule gives precisely the pair contractions of the phase. The [formal exponential](HJ-exponential.md) has polynomial coefficients \(p_n\), with \(p_0=1\). After the volume shift \(e^{icV}\), write \(L_N=K_N+ic[K_N,M_V]\) for the order-zero normal, where \(K_N\) includes the kinetic minus sign. Then
\[
 D_Xp_n=0,\quad L_Np_0=0,\quad
 L_Np_{n+1}+M_{U_N}p_n=0.
\]
[HJQuantum.branches](HJQuantum.lean) constructs both nonzero solutions. This is an exact coefficient identity for this ordering. Another prescription retaining a same-factor trace requires a new calculation. The recursion alone gives neither a state at \(\varepsilon=1\) nor a physical norm.

## Literature and limits

The underlying strategy of solving the classical Hamilton–Jacobi equation by gradient order and checking its integrability is established in [Parry, Salopek and Stewart, §III](https://arxiv.org/pdf/gr-qc/9310020#page=7) ([Consensus record](https://consensus.app/papers/parry-salopek-solving-the-hamiltonjacobi-equation-for-general/w:53ba7ace-2705-4672-904a-ca31734ea8c1/)). For a different large-volume quantum treatment and its handling of contact terms, see [Chakraborty et al., §3 and App. A.2](https://arxiv.org/pdf/2303.16315#page=36) ([Consensus record](https://consensus.app/papers/chakraborty-chakravarty-the-hilbert-space-of-de-sitter-quantum-gravity/w:17934fc6-99ae-4ffc-8492-123087874058/)). The Lean calculation tests one prescription on a compact torus. It does not establish its physical equivalence to either paper's setup or derive the latter paper's physical inner product.
