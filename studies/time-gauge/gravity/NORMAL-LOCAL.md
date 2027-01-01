# One local normal already excludes a symmetric pairing on the polynomial domain

Fix any smooth real lapse \(N\ne0\) on the three-torus. It may change sign or vanish on an open set. Consider the [ordinary ordered Hamiltonian](LORENTZIAN.md) and multiplication by
\[
             Y_f=\int f\,(\det q)^{1/4}\quad(f\text{ smooth and real}).
\]
On the full integrated polynomial waves **every sesquilinear form for which these operators are symmetric is zero**. No positivity, continuity, finite order, field moments or constraint equation is assumed. The interaction and cosmological constant are arbitrary. In fact symmetry of just the commutators \(P_f=i[H[N],Y_f]\) suffices. Any addition to \(H[N]\) commuting with the \(Y_f\) leaves this version unchanged. This is a statement about a particular domain and action.

## Why locality matters

1. A polynomial wave has finite degree in integrals of local densities, even when each density depends nonlinearly on the fields and their derivatives. For any two such waves of degrees \(d,e\), choose \(d+e+1\) disjoint small windows with inner profiles \(f_i\), such that \(\int(Nf_i)^2>0\). The [weighted window construction](AlgebraicWindows.lean) uses the range of \(N\) itself if \(N\) has a zero.
2. Split each local integral over the windows and their complement using smooth cutoffs equal to one on the inner profiles. Expand both polynomials. Every pair of summands \(p,q\) misses at least one common inner profile \(f\). Hence all local directional derivatives supported there kill both \(p,q\). The [cover](AlgebraicCover.lean) and [simultaneous decomposition](AlgebraicForms.lean) implement this at the level of the waves, allowing nonunique representatives.
3. For this ordering \(P_f\) is a first derivative supported in that window, with no term multiplying the state. On the other hand
\[
                     i[P_f,Y_{Nf}]=-\tfrac3{16}\int(Nf)^2\,1 .
\]
If \(F\) is the proposed pairing, \(F(p,P_fY_{Nf}q)=F(P_fp,Y_{Nf}q)=0\), and \(Y_{Nf}P_fq=0\). The commutator therefore forces \(F(p,q)=0\). Sum over the expansion.

See the [abstract local criterion](NormalLocalPair.lean), [first-order representation](NormalWaveShift.lean) and [metric conclusion](NormalLocalGravity.lean). In contrast to the [all-lapse argument](ALGEBRAIC.md), this one uses position information and gives no conclusion about arbitrary functionals solving just \(H[N]^*\ell=0\).

## An independent scalar route

At unit lapse the same result follows if the symmetric observables are \(H[1]\), the single position \(\int v^2\) and the smeared scalar positions \(Q_f=\int f\phi\). Here \(v=\sqrt{\det q}\). The [derived momentum](NormalWaveMomentum.lean) translates \(\phi\) by \(f\) and kills waves missing the window, while \(i[P_f,Q_f]=\int f^2\,1\). See [scalar_no_form](NormalLocalScalar.lean). The [force argument](NORMAL-MATTER.md) instead allows other representations.

The decisive property is the vanishing action on waves that miss a window. For example a density-dependent divergence term in the translation generator may spoil this property even when its commutator with positions is unchanged. The [bounded weak test](NORMAL-WEAK.md) and the test based on the traced curvature force treat separate hypotheses. Physical solutions obtained after reduction need not make this kinematic family symmetric.
