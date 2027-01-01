# Regulated normal commutators on the torus

Import `JetWardLimit`. The namespace is `ADM.Quantum.JetWard.Regulated`. The argument uses real inner products, hence applies to the real part of a complex one on a common invariant domain. Completeness and a common Hilbert space for different cutoffs are unnecessary. The three-torus, smooth real smears, half-density law and algebraic diagonal filtration come from `JetWardBound`.

## The output test at any one depth

At cutoff \(n\), let \(H_f\) be a symmetric real-linear family on the domain, \(\Omega\) its chosen seed, \(w\) an ordered list of \(k\) profiles and \(W_w\) their product in that order. Write
\[
 B_{fg}=[H_f,H_g],\qquad T(f,g,w)=B_{fg} W_w\Omega,\qquad
 \rho_X f=X\partial_0 f+\tfrac12(\partial_0X)f .
\]
The operator data and vectors may depend on \(n\). \(X\) is an arbitrary smooth real function on the torus multiplying the first coordinate vector. Write \(R_X T(u)\) for the sum replacing one entry of the entire tuple \(u\) at a time by its \(\rho_X\) image.

**`Ordered.strong`** proves \(\|T(u)\|\to0\) at any fixed length \(k\ge0\), for every fixed tuple, from just the following assumptions at that length.

* `Second` bounds \(\|T(u)\|\) along the sequence separately for each fixed tuple.
* `Off` gives \(\|T(f,g,w)\|\to0\) for `Apart` pairs. These are pairs separated by a strict gap in the absolute value of a smooth function. Their closed supports are disjoint. The \(w\) entries are unrestricted.
* `Lower` requires the norm of \(T\) to be separately lower semicontinuous in each smooth profile at each cutoff.
* `FullSpatial` is the scalar limit
\[
 \langle R_X T(u),T(v)\rangle+\langle T(u),R_X T(v)\rangle\longrightarrow0
\]
for each \(X,u,v\). No other word lengths, bounds on the individual summands of the output, joint norm limit or predetermined support of a limiting kernel enter.

`Ordered.regulated` obtains these conditions from `Second`, weak smooth smearing of the normal matrix elements at each cutoff (`Smeared`), a disjoint commutator matrix test between words of lengths \(k+2,k\) (`WeakAt`), and `WeakHD` at \(j=k+2\). The latter asks for skew generators \(D_X\) at each cutoff. Its only asymptotic tests are the vanishing of \(D_X\Omega\) against words of length \(2j\), and the vanishing of matrix elements of \([D_X,H_f]-H_{\rho_X f}\) with \(2j-1\) exterior normals, at least \(j\) on the bra. With an exact action, a killed seed and weak smearing of the spatial generators, `Ordered.represented` needs only `Second` and `WeakAt` in addition. The identity \(\rho_{f\cos x_0}\sin x_0-\rho_{f\sin x_0}\cos x_0=f/2\) supplies normal smearing.

## What two commutator moments can test

`Stage.moment_sq` gives \(-\langle v,B_{fg}^2v\rangle=\|B_{fg}v\|^2\). Under exact representation, finite limits of this scalar on each \(W_w\Omega\), zero for separated pairs, already force all such limits to be zero (`Ordered.represented_moments`). The first moment is unnecessary. Skew symmetry automatically kills the real diagonal of \(B\). This says nothing by itself about the mean of a Hermitian \(iB\).

Without a represented spatial action the additional Ward input matters. `square_iff` proves that `FullSpatial` is equivalent to the following test using norms alone. With \(a=T(u)+T(v)\) and \(b=R_XT(u)+R_XT(v)\), require \(\|a+b\|^2-\|a-b\|^2\to0\) for every pair of tuples, including repeated ones. `Ordered.moment_limit` applies directly to this version. Finite diagonal values of the individual moments alone do not imply covariance. The polarization test involves sums of outputs that can have different smearings.

`Ordered.second_zero` kills every nonnegative proposed lower bound for the limiting second moment. `Ordered.shift` kills a proposed shift vector agreeing with the output up to norm error tending to zero. `Ordered.readout` needs only agreement of matrix elements with bounded cutoff bras when the proposed vector lies in the closed span of the corresponding physical tests. Outside that span `Fades.read` gives just orthogonality. `Ordered.cyclic` specializes to normal-word bras. These statements require an actual comparison with the proposed shift. No gravitational shift operator or Hilbert representation is postulated by the construction. In the exact single-domain case `Stage.exact_closure` gives vanishing on the closure of the real span of all words inside the domain.

## How the proof removes topology and support assumptions

`Lower.equibounded` derives a common finite jet ball bound from the pointwise bounds. If it failed, there would be profiles with derivatives through order \(n\) bounded by \(2^{-n}\) but diverging outputs. Each subseries selected by a binary sequence is smooth and periodic. Baire on the Cantor cube bounds a whole cylinder of subseries. Toggling a free bit and iterating this argument over the slots contradicts divergence. `Regular.lower` and `Regular.growth` include separate weak continuity as a special case.

`Caps.gram` builds a real bilinear form by ultrafilter limits of scalar products of algebraic tensor inputs. Cauchy–Schwarz proves its null-space property. `Ordered.vanish` uses only contact on a specified alternating pair. The proof groups slots whose profiles can meet on a common patch. Smooth cuts split off separated spectators. Induction on the number of remaining active slots gives localization against the other slots, since either the designated pair separates or a smaller active group remains. Smooth vector fields supported around that group leave all spectators fixed.

On the patch, divide the sine or cosine coordinate into \(O(N)\) smooth strips. Each difference of its multipliers in two slots costs \(N^{-1}\) on a common strip, while the common jet estimate grows by at most \(N^m\). Hence enough such differences annihilate every Gram row. The weight on diagonal layer \(l\) is half the number of active slots plus \(l\). The existing one-dimensional Ward identity kills weights above one, successively lowering the layer. At two slots and weight one, transporting the remaining sine and cosine slides by arbitrary smooth vector fields allows every smooth multiplier to slide across the slots. Alternation then kills the pair. This constructs the required diagonal descent. No delta kernel is assumed.

## Weaker nested tests and a sharp failure

`regulated` uses only the two Gram laws for \(B_{fg}\Omega\) and \([B_{fg},H_h]\Omega\), their pointwise norm bounds, weak smearing and disjoint matrix tests at \((2,0),(3,1),(4,0)\). Both vectors vanish in norm. Write \(S=B_{fg}H_h\Omega\). If \(\|S\|\ge\gamma>0\) eventually then for every \(0<\eta<\gamma\), eventually
\[
 \|B_{fg}\Omega\|\ \|H_h^2B_{fg}\Omega\|\ge(\gamma-\eta)^2 .
\]
Both \(\|H_h^2 B_{fg}\Omega\|\) and \(\|H_h S\|\) diverge. For any \(v\) with \(\|v-S\|\to0\), \(\|v\|\ge\gamma\), even \(\|B_{fg}\Omega\|\,\|H_hv\|\ge\gamma(\gamma-\eta)\) eventually. These are `Collapse.cost`, `blowup`, `second_fourth`, `target_cost` and `target_blowup`. Bounded graph-norm tests against \(S\) tend to zero (`Collapse.weak`). For right-nested laws through arity \(d+2\), `arbitrary_word` gives strong disappearance through \(d\) spectators if individual word norms are bounded at lengths \(2\) through \(2d+2\). `Controlled.matrix` uses fewer bounds for weak tests.

`Example` is a seven-dimensional real counterexample to discarding the distinction between the two Ward inputs. Put \(N=n+1\), \(H_f=N(f(0)X+\partial_0 f(0)Y)\), \(\Omega_n=\sqrt{1-N^{-6}}\,e_0+N^{-3}e_1\) with the displayed symmetric matrices in `JetWardLimitExampleBase`. Disjoint brackets vanish exactly. All words through three are bounded and the nested tests hold. At \(f=h=1,\ g=\sin x_0\) the three squared norms of \(B\Omega_n,S,H_h^2B\Omega_n\) equal \(4/N^2,4,12N^2\). Even the normalized vector proportional to \(\Omega_n+H_1\Omega_n\) tends to \(e_0\) while its second moment tends to four. The example fails the output Ward and weak mixed tests by `Example.no_square` and `Example.no_weak`. It does not furnish a covariant nonzero shift.

All modules were checked separately with `lean -j2 --trust=0 -DwarningAsError=true`. `JetWardLimitCheck` audits the main declarations.
