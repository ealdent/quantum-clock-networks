# Recovering a local tidal measurement with a moving quantum reference

**A positive result for free gravitons on the cubic torus.** There are isometries \(J_R\) of the full two-polarization radiative space into its translation-neutral subspace, with these properties.

1. On every compact time interval, after removing a common phase, free propagation on the output approaches the encoded input propagation on every fixed state.
2. For any fixed finite ordered product of the transported free fields, the same comparison holds on the finite-particle core. The field moves the reference together with the radiation.
3. The commutator of two such electric or magnetic Weyl probes tends to the [de Sitter tidal commutator](SliceWeylLocal.md), including the normalization in the observer's orthonormal frame. The limit vanishes at the separated sites specified below. At the same site it stays nonzero for nearby distinct proper times.

This answers a problem raised by the [axis reference counterexample](SliceWeylBand.md). Choosing a physical reference changes the energy gaps seen by the field. Simply imposing the total momentum constraint does not determine the resulting spacetime response.

## The construction

Let \(\mu\) be an occupation with total momentum \(P\). For each of the three axes \(i\), add two wave quanta with momenta
\[
       L e_{i+1},\qquad -L e_{i+1}-P_i e_i,
\]
where the axis index cycles modulo three. Choose \(L\) to be the least integer at least \(R\) and strictly larger than every component magnitude of the old momenta and of \(P\). The six new labels, including repetitions, are exactly those of greatest component magnitude in this enlarged occupation. Removing them recovers the input. This proves injectivity even when the domain includes arbitrarily high momenta. See the [occupation map and its inverse](SliceWeylReserve.md).


For each fixed \(\mu\), eventually \(L=R\). The added energy is
\[
 6R+\sum_i(\sqrt{R^2+P_i^2}-R),\qquad
 0\le E(J_R\mu)-E(\mu)-6R\le |P|^2/(2R).
\]
Here \(J_R\mu\) denotes the encoded occupation. Extend this injection to amplitudes, setting unused coefficients to zero. [`six` and `six_simulates`](SliceWeylSix.lean) give a concrete instance of the [operator comparison](SliceWeylLift.md),
\[
 \sup_{|t|\le T}\|U_tJ_Ra-e^{-6iRt}J_RU_ta\|\longrightarrow0 .
\]
Subtracting the constant \(6R\) in the comparison does not make the energy cost disappear. [`six_separation`](SliceWeylSix.lean) combines the construction with [the missing-frequency result](SliceWeylEscape.md). On an interval of positive length the infimum error for simulating the vacuum and a unit wave is zero. No neutral pair attains it. The [finite observation calculation](SliceWeylCrossover.md) gives a projection measurement whose signal changes with the ratio of observation duration to \(R\).

## Which fields are compared?

At the reference epoch, transport each field by \(J_R\) on the image of the finite-particle core. An insertion changes the six extra quanta according to the new occupation. Evolve this operator in the Heisenberg picture using the **actual free group** on the encoded states. The image is preserved, as each encoded occupation is an energy eigenvector. The common scalar cancels between backward and forward evolution. [`probe` and `standard`](SliceWeylCarrierBase.lean) identify the corresponding input packet with the Weyl field at conformal time \(\eta_c(t)\).


[`device_limit`](SliceWeylCarrierDevice.lean) compares the commutators of the actual encoded operators \(D^R\) with those of the original tetrad operators \(W\). Each insertion carries its own factor \(\sqrt{\hbar}/(2a(t)^3)\). For all electric and magnetic components, fixed positions \(x,y\), fixed smearing profiles and a fixed core vector \(\xi\), uniformly over compact sets of proper-time pairs,
\[
 \|[D^R_{r,x},D^R_{t,y}]J_R\xi-J_R[W_{r,x},W_{t,y}]\xi\|\to0.
\]
If the profiles have chord radii \(\delta,\epsilon\), the [spacelike estimate](SliceWeylCarrierFrame.lean) gives zero in the limit whenever
\[
 \delta+\epsilon+\tfrac12|\eta_c(t)-\eta_c(r)|
 <\max_j|\sin((x_j-y_j)/2)|.
\]
For \(\hbar>0\), the same component at \(x=y\), and a nonzero input, [`timelike`](SliceWeylCarrier.lean) gives a strictly positive lower bound at every sufficiently close but distinct time \(t\), for all sufficiently large \(R\) depending on \(t\). No uniform separation is claimed as \(t\to r\).


## Physical scope

The reference is an extended quantum system. This construction assumes access to operations on its entire encoded sector. It does not give an apparatus made of bounded local operations. Exact neutrality here solves the residual rigid translations in the linear radiation model. The underlying de Sitter expansion, the time assignment and the proper-frame normalization are inputs. Neither nonlinear propagation with this ultraviolet preparation nor a representation of arbitrary quantum changes of slicing follows. The strong comparison also does not say that the encoded states themselves converge as \(R\) grows.
