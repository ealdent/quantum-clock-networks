# Resolving a log-scale difference of order ℏ from interior data

Import `TorusShort`, namespace `ADM.Quantum.TorusAtlas.Clip.Short`. The construction uses one of the five homogeneous gravitational degrees of freedom. It gives an absolute calibration and a matching order of occupation cost for fixed contrast in a single preparation. No matter clock, externally driven pulse or data beyond the chart are needed to evaluate the limiting calibration.

## Two preparations of the geometry in one pure state

Fix the atlas, a [window](TorusClip.md) of radius \(a\) and shear direction \(g\). Let \(s\) be the reference log scale and put \(h=\hbar>0\), \(\kappa=-4/c\). The physical evolution uses the factor \(\kappa/h\) (`exact_rate`). Hold all oscillator widths fixed while varying \(h\).

`interior` chooses an arbitrarily small nonzero comoving shear momentum \(p\), with \(|p|<a/4\). It also supplies the [classical vacuum clock](TorusHomogeneous.md) through this very datum \(d_p=(s,0,p\,e_g)\). The expansion
\[
 (H(d_p)-H(s,0,0))/p^2\longrightarrow e^{-3s}
\]
gives \(K=H(d_p)>L=H(s,0,0)\). The signed frequency \(\nu=\kappa(K-L)\) and \(p\) are chosen before the widths, Planck constant or spatial sections. The two energies are values of the reduced Hamiltonian at the launch scale. The formula uses no solution of the time-dependent Schrödinger equation for purposes of calibration.

Use the [positive occupation packet](TorusShearPacket.md) \(q_h\) at \(z=ip/(\sqrt2\rho)\) on this shear mode, and let \(\Omega\) be the occupation vacuum. Both are normalized and belong to the exact zero-translation-charge space. Their inner product is exactly zero. Prepare
\[
 X_h=(\Omega+q_h)/\sqrt2,\qquad Y_h=(\Omega+i q_h)/\sqrt2.
\]
Launch \(X_h\) and test the rank-one projectors of \(X_h\) and \(Y_h\) on separate copies. All vectors used in preparation and detection are finite sums, supported on the one shear mode and the vacuum with the hard bound \(h\,|\mu|\le e\,|z|^2+h\) (`preparation`). This is a bound at the apparatus, with no restriction on intermediate occupations.

## The two binary probabilities

Write \(r=s+hv\). `Calibrated` gives uniform convergence on every fixed \(0\le v\le D\) of the two yes-probabilities,
\[
 \begin{split}
 P_X(v)&=|\langle X_h,U_h(s,r)X_h\rangle|^2\to(1+\cos(\nu v))/2,\\
 P_Y(v)&=|\langle Y_h,U_h(s,r)X_h\rangle|^2\to(1-\sin(\nu v))/2.
 \end{split}
\]
In particular \(P_X(0)=1\) exactly and \(P_X(\pi/|\nu|)\to0\). The sign of the sine term distinguishes the branches. There is also a two-sided interval about zero with a nonvanishing derivative in the second test. On the **whole** interval \(0\le v,w\le\pi/|\nu|\), for every sufficiently small \(h\),
\[
 \|(P_X(v),P_Y(v))-(P_X(w),P_Y(w))\|_\infty
 \ \ge\ \sigma |v-w|,\qquad \sigma=|\nu|/(4\pi).
\]
This is an exact separation at finite \(h\). The proof compares the chord of the limiting semicircle to its perturbation using convergence of **derivatives**. A uniform bound on probability errors alone would lose arbitrarily short separations.

`readings` gives an inverse using the finite-\(h\) probabilities. A second estimator needs only the ideal pair. Take the closest ideal pair in the maximum norm to the two empirical frequencies, choose any minimizing \(v_*\) in the interval and return \(s+hv_*\). For every \(\epsilon>0\), all sufficiently small \(h\), all points in that interval, every \(\eta>0\) and \(N\ge1\) independent shots per setting, `risk` proves
\[
 \Pr\{|s+hv_*-r|>h(\eta+\epsilon)/\sigma\}\le 2/(4N\eta^2).
\]
There is no asserted useful universal value of the threshold in \(h\). A sufficiently small kick reduces the frequency and increases the required interval in \(v\).


## Why exterior choices and spectators drop out at this scale

The proof separates two hypotheses. `Stable` is time equicontinuity in operator norm at launch, **before** the factor \(\kappa/h\). `Center` asks for bounded invariant symbols at launch that tend to the prescribed energy as \(h\downarrow0\) and the scaled labels tend to the prescribed center in the product topology. The functions can depend on \(h\). The [localization criterion](TorusPacket.md) makes the residual \(\|(A_h(s)-K)q_h\|\) tend to zero. The same argument gives the reference residual on \(\Omega\). Variation of constants bounds the error in replacing the evolution on these vectors by the two phases \(e^{-i\kappa Kv}\), \(e^{-i\kappa Lv}\). After changing to \(v\), the factor \(1/h\) has canceled. Differentiating the matrix elements gives the derivative estimate using the same assumptions.

The weak compact image of all clipped data ensures the center condition even with unobserved modes. `uniform_choice` gives a single small-\(h\) threshold for a specified ideal-pair accuracy and exact separation, for the continuum and **all** spatial cutoffs including the empty one, for each fixed frame. This includes all five exterior perturbations in [the continuation test](TorusChoice.md). Other continuations satisfying the same abstract hypotheses also have the same limiting pair. At fixed \(h\) a change of continuation can still change the probabilities. The shear experiment cannot by itself certify propagating waves.

## A necessary cost, including arbitrary high-frequency spectators

For fixed widths, a chosen family of sections, \(\epsilon>0\) and \(D\ge0\), `expense` supplies a **fixed finite set** of oscillators \(R\) and \(m>0\). For all sufficiently small \(h\), all neutral unit vectors \(\psi\), \(0\le v\le D\), and \(\|B\|\le1\), if
\[
 |\langle U\psi,B U\psi\rangle-\langle\psi,B\psi\rangle|\ge\epsilon ,
 \quad U=U_h(s,s+hv),
\]
some \(i\in R\) has mean occupation greater than \(m/h\). More precisely a finite partial sum already exceeds this bound, so existence of a finite number expectation is unnecessary. `hard_cost` gives the corresponding obstruction for hard cutoffs. The proof uses finite marginal second moments to force vacuum localization if all the tested means are too small. A common phase then bounds the contrast for every such operator. No upper bound on the energy or occupation of the untested modes is assumed.

This matches the order of the sufficient hard bound. The constants are not optimized. It is a statement about one preparation over the specified time range, and gives no lower bound for protocols with an unbounded number of copies. It resolves a scale difference within a chosen expanding or contracting chart. Identification with proper time requires a physical trajectory and a separate geometric calibration.
