# Unitary tidal pulses on the nonlinear clock

Import `TorusCanonicalKick` in `ADM.Quantum.Osgood.Quadratic.Canonical`.
Fix a calibrated `Measurement s c a` with \(c\ne0\). For a smearing profile \(p\), tidal component \(b\), position \(y\) and strength \(l\), `Measurement.fire` exponentiates the actual Hermitian probe on the translation-neutral Hilbert space. The sign convention is \(\exp(i l P)\). The comparison uses the isometric preparation \(J_h=\text{state}(h)\), including its conformal reference phase.

## One pulse

At any fixed auxiliary number cutoff \(N\), `fire_fixed` gives
\[
 \big\| e^{i l P_{N,h}(t,y)} J_h x -
          J_h e^{i l B_N(\operatorname{epoch}(s,c,t),y)}x \big\|\longrightarrow 0 .
\]
Here \(B_N\) is the number-compressed radiative meter, and \(P_{N,h}\) is the installed physical probe. The limit is uniform in matched frames, all chart readings, bounded strengths, compact sets of positions and compact sets of radiative input vectors.

The key estimate `Kick.bound` differentiates \(e^{-irP}J e^{irB}x\). It bounds the displayed norm by \(|l|\) times a uniform generator error along the free pulse orbit. Translation covariance puts all such intermediate inputs in a compact set for fixed \(N\). This uses a one-operation generator estimate even when the encoding is not multiplicative.

`Kick.cutoff_epoch` passes from the compressed exponentials to \(U=\text{Fock.Pulse.localUnitary}\) uniformly on the same compact tests by spatial and temporal translation, isometry, and a finite net. `Measurement.fire_limit` combines the two steps. Each requested tolerance holds for all sufficiently large \(N\), then for all sufficiently small positive \(h\) at that \(N\). No particle-count condition is imposed on \(x\).

## A common choice and ordered products

`fire_schedule` and `fire_program` produce a single \(N(h)\to\infty\) for any fixed countable list of profiles and slots. This uses separability of the input Hilbert space and the uniform 2-Lipschitz bound for the fixed-cutoff error as a function of the input. The selection is made before specifying any compact test set, pulse strength bound or word length. `fire_pair` specializes to two choices with independent profiles and slots.

`Fires.two` gives norm convergence of an actual ordered product of two pulses on one preparation to the corresponding product of free unitaries followed by \(J_h\). The right factor acts first. `fire_words` handles arbitrary words of bounded length from any finite part of the countable list. Positions, times and strengths may vary independently at each step. Compactness of the reachable free states and isometry of every physical step permit iteration with no fresh preparations.

## Fixed apparatus

`Apparatus.fixedKick` belongs to the finite wave instrument algebra, is unitary, and has support within the original carrier and clock band. It depends on \(h,N,p,b,y,l\), independently of the clock reading and the matched frame. `Apparatus.fire_eq` proves exactly
\[
 e^{i l P_{N,h}(t,y)} = U_{\rm clock}(t)^*\,
       \text{fixedKick}(N,p,b,y,h,l)\, U_{\rm clock}(t).
\]
`fireWord_eq` retains this formula factor by factor and `fireWord_unitary` gives unitarity at every scale. For an abstract measurement, unitarity follows for sufficiently small \(h\) from `probe_control`.

The result is strong convergence on encoded inputs. It gives neither an operator-norm limit nor a quantitative cutoff rate. The free target uses the rescaled conformal tidal field. The finite physical probes need no exact locality or exact free field commutation law.
