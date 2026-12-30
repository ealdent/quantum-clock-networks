# Characteristic directions of the finite TT chart

Import `LatticeCharacteristic` and open `ADM.Quantum.LatticeChart`. For a reconstructed `u : Chart S s c` and any `hd : Inside s u.t d`, the characteristic vectors at \(d\) are exactly

\[
  v=v_s X+\sum_{j=0}^2 a_j T_j,\qquad
  X=\operatorname{canonicalField}(-4/c,u.H,d),\qquad
  T_j=\operatorname{translationVelocity}(j,d).
\]

The first coordinate of \(d=(s',x,p)\) is log scale. Its velocity \(v_s\) is the clock speed, and the three \(a_j\) are real. The test space is \(K_d=\ker D\mu_d\) for the actual residual charge \(\mu=\mathrm{moment}\). A characteristic lies in \(K_d\) and pairs to zero against every member of \(K_d\). The translation generators may be dependent. At zero TT data all three vanish.

## Using the result

* `u.characteristic_iff hd v` gives the displayed formula in both directions. `u.characteristic_span hd v` gives membership in the real linear span. `u.characteristic_near` gives the latter throughout a neighborhood of the homogeneous input.
* With `hs : v.1 = 1`, `u.characteristic_unit_iff hd hs` fixes the coefficient of \(X\) to one. `u.characteristic_difference` expresses the difference of any two characteristics of equal clock speed as a translation. The coefficients may be nonunique.
* `u.characteristic_unit_test` gives \(D F_d[v]=D F_d[X]\) for each differentiable real test invariant under translations near the identity at \(d\). `u.characteristic_test_eq` compares two characteristics of equal speed.
* `u.smearedKernel_iff hd v` identifies \(K_d\) with the simultaneous vanishing of the derivatives of **all** smeared ADM normal and shift constraints after composition with the finite reconstruction. `u.vacuum_iff hd` identifies the vacuum level with \(\mu(d)=0\).

## Sign and proof

The actual pullback `u.liouville` has a volume contribution \(c\,dV\). `u.reducedLiouville` subtracts it using `LatticeReduced.dVol` and the chart metric variation. By `u.canonical`, on the whole open box the remainder evaluates to

\[
 \theta_d(v)=\sum_{i,b}p_{ib}v_{x,ib}-\kappa H(d)v_s,
 \qquad H=u.H,\qquad \kappa=1/(-c/4)=-4/c.
\]

`u.reducedLiouville_hasFDerivAt` differentiates with the test vector held fixed. `u.minusExterior_reducedLiouville` and `reducedOmega_apply` yield

\[
\begin{aligned}
 \omega_d(v,w)
  &=D[\theta(\cdot)(v)]_d[w]-D[\theta(\cdot)(w)]_d[v]\\
  &=\sum_{i,b}(v_{x,ib}w_{p,ib}-v_{p,ib}w_{x,ib})
    +\kappa\big(DH_d[v]\,w_s-DH_d[w]\,v_s\big).
\end{aligned}
\]

For a general differentiable \(H\), `reducedOmega_kernel_iff` proves the unrestricted kernel is the line through \(X\). The canonical pairing suffices on zero-clock tests because any test \(w\) can be replaced by \(w-w_sX\). Individual position and momentum probes separate the remaining components.

Under local translation invariance, `reducedOmega_translation` gives \(\omega_d(T_j,w)=D\mu_d[w]_j\). Differentiating the charge shows \(D\mu_d[T_j]=0\), and skew symmetry gives \(D\mu_d[X]=0\). Conversely, if \(\omega_d(v,\cdot)\) vanishes on \(K_d\), it is a linear combination of the three components of \(D\mu_d\) by `mem_span_of_iInf_ker_le_ker`. Subtracting the corresponding translation from \(v\) leaves a vector in the unrestricted kernel. This proves `reducedOmega_annihilator_iff` even at a rank drop.

## What a linearized variation means

`mem_momentKernel_of_curve` puts every velocity of a differentiable fixed-charge curve in \(K_d\). The converse can fail. At \(d_0=(s,0,0)\), `momentKernel_origin` gives \(K_{d_0}\) equal to the entire input space. By `u.vacuum_velocity_origin_iff v`, a differentiable input curve through \(d_0\) with velocity \(v\) and vacuum reconstruction near zero **exists if and only if** \(\mu(v)=0\). The charge is quadratic in the TT variables. Taking the limit of the charges of difference quotients proves necessity. A straight line proves sufficiency. `u.nonintegrable_velocity i` exhibits the failure at every included site \(i\) by choosing unit sine position and unit cosine momentum there.

The classification concerns classical variations of these finite inputs. It makes no claim about the kernel on arbitrary ADM variations, evolution of the lapse and shift, or quantization.
