# A nonlocal clock on the flat branch

The metric itself can supply a reference half-density even at flat data. The price is a global normalization. In `ADM.Quantum.Yamabe` write $v=\sqrt{\det q}$, $\sigma=\sqrt v$, and choose the conformal representative $q_*$ of constant nonpositive scalar curvature with $\operatorname{avg}v_*=1$. Here `avg` uses normalized coordinate measure on the $2\pi$-periodic torus. The corresponding physical volume unit is $(2\pi)^3$. Define

$$
 \sigma_* = \sqrt{v_*},\qquad
 T_r(q)=r^{-1}\log(\sigma/\sigma_*),\qquad
 r=-3c/8\ne0.
$$

The normalization sets a zero. The sign of the volume-phase branch sets the direction. A chosen volume standard is needed for a dimensionless logarithm.

## Which results require outside analysis?

`Yamabe.lean` proves `global_iff_analytic`. Coverage of every smooth ADM configuration is equivalent to the conjunction of two precise propositions.

* `Solvable` asks for a positive smooth periodic solution of $u R_q - 8\Delta_q u=k u^5$ for some real $k$. On the closed three-torus this follows from [Schoen, Theorem 3, p. 493](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-20/issue-2/Conformal-deformation-of-a-Riemannian-metric-to-constant-scalar-curvature/10.4310/jdg/1214439291.pdf#page=15). In dimension three the conformal exponent is four.
* `NoPositive` rules out everywhere strictly positive scalar curvature. See the [three-torus statement of Schoen and Yau, Corollary 1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/59/11113-Shing-Tung_Yau_216.pdf#page=1). The identity map of the compact oriented three-torus also has degree one, so [Schoen and Yau, Corollary 2, p. 168](https://archive.ymsc.tsinghua.edu.cn/pacm_download/59/11170-Shing-Tung_Yau_358.pdf#page=10) applies. Their conclusion for nonnegative scalar curvature is stronger than what is used here.

The manifold theorems and the identification of smooth torus fields with periodic lifts remain external. Lean uses neither as an axiom. General results carry `Admits z` or equivalent hypotheses. The total definition `canonical` falls back to the input outside this domain. No geometric claim about that fallback is needed. Lean proves constant rescaling to the stated volume convention. There is no assumption of differentiability of the elliptic solution map in the metric.

## What the proofs establish

1. `ric_conformal` derives the finite law from the actual ADM Levi-Civita scalar. For $q'=u^4q$, $u>0$, it gives $u^5R_{q'}=uR_q-8v^{-1}\operatorname{div}(v q^{-1}\nabla u)$. The proof integrates the checked first variation along $u_t=1+t(u-1)$. If $q$ is already normalized with constant $k\le0$, integration by parts and $3u^2\le u^6+2$ give
   $$
   \operatorname{avg}(v'R_{q'})\ge k+8\operatorname{avg}(v\,|\nabla u|_q^2)
   $$
   for every normalized competitor. Applying this in both directions and using positivity of the inverse metric proves `UnitMetric.unique`. The conclusion concerns the metric. The scalar field stays free.
2. `explicit_flat` proves existence internally for every $q=f\delta$, $f>0$, with arbitrary scalar. Here $\sigma_*=1$ and $T_r=3\log f/(4r)$. `overlap_negative` gives a smooth unit-volume example in the local Chern chart for every prescribed $k<0$, using the rotating block with $a^2-b^2=1$ and $R=-b^2/2$. On the overlap the two times differ by the conformally fixed profile $r^{-1}\log(\sigma_{\rm Chern}/\sigma_*)$.
3. `reference_nonlocal` and `clock_nonlocal` give an explicit counterexample to germ locality at the flat datum. Independent periodic stretches have factors $1+s\partial_i X_i$ with positive small $s$, all equal to $1+s$ near zero. Their diagonal squared metric has Ricci tensor zero and mean volume one. Scaling it by $(1+s)^{-2}$ gives the exact flat metric near zero with the same vanishing scalar field. The clock there differs from the flat clock by $-3\log(1+s)/(2r)$.
4. `run_clock`, `drift_clock` and `reconstruct` show that arbitrary pointwise conformal evolution generates exactly the prescribed clock profile and that $q=e^{4rT_r/3}q_*$. The actual drift is twice $c$ times the ADM normal symbol applied to the volume momentum.
5. `CompleteShift` asks for material curves through every spacetime point and for pure-shift transport through every test configuration at any time. `Drifts` checks the actual smooth field equations for the shift plus the volume-phase drift on all real parameters, including all spatial jets. For a mixed path $Z$ and pure shift $Y$ with $Y(0)=Z(0)$, put $C(A,B)=\mathrm{tr}(q_A^{-1}q_B)$. Against any transported metric $W$, the product $C(Y,Z)C(Z,W)$ has material derivative zero. It therefore equals $3C(Y,W)$. Positive metric probes separate symmetric tensors, so $Z$ stays conformal to $Y$. Uniqueness now transports the normalized representative. Hence `Drifts.material_rate` proves $dT_r/dt=N$ on material trajectories with $\dot x=-X$, without postulating an accumulated lapse. The reference transforms as a half-density. `shear_complete`, `shear_reference`, `shear_clock` and `sheared_profiles` check finite pullbacks $x^0\mapsto x^0+t p(x^2)$ for arbitrary smooth periodic $p$, including realizations with arbitrary advected initial time and lapse. The general spatial flow existence theorem is outside this proof.
6. Two spatially invariant signed readings are $A=\operatorname{avg}(v_*T_r)$ and $B=\log(\operatorname{avg}v)/(2r)$. Their rates are $\operatorname{avg}(v_*N)$ and $\operatorname{avg}(vN)/\operatorname{avg}v$. Both are strictly increasing under an everywhere nonnegative, spatially nonzero lapse at every time. The volume result alone needs neither a Yamabe solution nor completeness of the shift.

## What resolves the periodic ambiguity?

At fixed shape and in a common spatial identification, equality of the four oscillator probabilities for every smooth test gives $\Delta B=n\,2\pi/m$, $n\in\mathbb Z$, for nonzero $m,r$. Thus a coarse volume-time window of diameter strictly less than $2\pi/|m|$ suffices to determine the entire metric within its class. `alias_sharp` gives different metrics at the boundary with identical probabilities. The extra reading is geometric. The oscillator alone leaves the period unresolved.

These clocks respond to a specified leading volume-phase drift. Spatial covariance does not make $T_r(x)$ at a coordinate label a Dirac observable. A full normal gauge reduction, exact quantum dynamics beyond this drift and a physical measurement of volume remain separate issues.

The umbrella import `Yamabe` covers 30 modules. Incremental Lean 4.24.0 checks used `-j2 --trust=0 -DwarningAsError=true`. All 100 printed dependency checks used at most propositional extensionality, classical choice and quotient soundness.
