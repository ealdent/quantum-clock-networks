# Exponentiating the radiative tidal field

In `ADM.Slice.Tidal.Fock.Pulse`, let \(a\) be a square-summable complex packet on signed momenta and both helicities, with both zero-momentum entries absent. Write \(A=\mathrm{radiation}(a)\) on the dense finite-particle domain `Core`. The domain permits infinite momentum support.

## A unitary on every sector

`U a ha h0 s` is a strongly continuous unitary group on all of `Fock.Space`. For any finite-particle vector \(v\), `U_series` gives
\[
 U(s)v=\sum_{k=0}^\infty \frac{(is)^k}{k!}A^kv .
\]
`power_norm` and `cutoff_norm` bound both the unrestricted powers and the powers of the compressed field by
\[
 \|v\|\prod_{j<k}\sqrt{(4(n+j)+2)\sum_m |a_m|^2},
\]
where \(n\) bounds the particle number of the input. The resulting exponential majorant is summable for every complex argument. On the antidiagonal \(k+l=d\), the binomial identity gives the analogous majorant with radius \(|z|+|w|\) and the larger of the two squared packet norms. Thus `mixed_entire` permits arbitrary rearrangement of the two-field norm series, without assuming commutation.

The compressions agree with each power once the cutoff reaches \(n+k\). Hence the exponentials converge uniformly for bounded strengths and bounded vectors of each fixed particle cap (`cap_limit`). Isometry and density then give strong convergence uniformly over bounded strengths for each Hilbert vector (`U_uniform`). The group law, inverse and unitarity pass to this limit.

## The generator and the spacetime labels

`U_deriv` gives \(\frac{d}{ds}U(s)v=iU(s)Av\) on `Core`. To match this sign, `generator` uses the project's Stone construction for \(s\mapsto U(-s)\). The test \(\langle A v,x\rangle=\langle v,y\rangle\) for all finite-particle \(v\) passes to the entire vector series. Integrating the resulting scalar derivatives against the dense test vectors gives the strong orbit derivative for \(x\). Thus `generator_graph` identifies the full self-adjoint graph with the weak adjoint test. Taking two orthogonal complements in the two-copy Hilbert space gives `selfadjoint_closure`. This also proves essential self-adjointness of the original radiation field.

`U_cov` and `U_shift` transport the pulse under the free spacetime translations. For the rescaled conformal tidal smearing `read p u r y`, `localUnitary p u s r y` gives the exact bounded pulse. Its joint continuity includes strength, time, spatial position and input vector. The pulse acts on every particle sector. The proof neither requires it to preserve the finite-particle domain nor asserts operator-norm convergence of the cutoff sequence. This construction concerns the free radiative Fock theory.
