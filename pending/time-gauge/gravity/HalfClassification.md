# All symmetric pairings on the one-channel ADM tests

Fix an interaction \(u\), a cosmological parameter \(\Lambda\) and the existing reference for \(E=u+2\Lambda\). The domain consists of finite polynomials in the top generators \(I[f\sqrt v\,E]\) and all negative-weight labels. Write \(\rho\) for its reduction to the residual half-density polynomial algebra, \(e\) for the seed, and \(B_f\) for the residual field. All results are in `ADM.Quantum.Half.Classification`.

## What the symmetries force

Let \(J\) be complex-linear into a positive inner product space, with \(\|Je\|=1\). Spatial and normal symmetry on these tests are equivalent to the existence of a probability measure \(\mu\) on \([0,\infty)\) with all moments finite and
\[
\langle Jp,Jq\rangle =
\int \left\langle
\operatorname{embed}(\operatorname{rescale}_{\sqrt t}\rho p),
\operatorname{embed}(\operatorname{rescale}_{\sqrt t}\rho q)
\right\rangle\,d\mu(t).
\]
This is the integral of the kinematical Gaussian inner products. It differs from multiplying the two separate Gaussian expectations inside the integral.

Spatial symmetry alone forces descent to \(\rho\) by the universal kernel theorem. Use the actual section of \(\rho\) to define the residual vacuum functional \(\ell\). Normal symmetry moves each \(B_f\) to the right in a matrix element, yielding \(\ell((\rho p)^*\rho q)\). Spatial symmetry gives \(\ell(D_Xa)=0\) since \(D_X1=0\). The half-density moment theorem applies without any continuity assumption. All representing measures for a fixed pairing have the same power moments. Measure uniqueness is not assumed.

Conversely, the realization sends \(p\) to the displayed vector-valued function of \(t\) in \(L^2(\mu;\mathcal F)\). Its image is dense in the closed subspace it generates. The proof establishes continuity of the fibre vector, square integrability, the inner product, normalization and both symmetries. Density in the entire ambient direct integral is not required.

## What survives and how to select a single Gaussian

The measurable mean \(m=\int t\,d\mu=\|JH'_1e\|^2\) is the coefficient of the two-normal kernel \(m\operatorname{avg}(fg)\). There are exactly two cases.

* If \(m>0\) the kernel is exactly the low ideal. A nonzero reduced polynomial survives in every positive variance fibre.
* If \(m=0\), \(Jp=\operatorname{point}(p)Je\). The kernel is the larger point-evaluation kernel and the pairing is rank one.

On the compact torus the spatial test uses exact factorization in disjoint smooth windows. No infinite-distance limit is invoked. For every pair of cutoffs \(b,c\) with \(bc=0\), form arbitrary polynomials of actual normal operators on the seed with smearings fixed by \(b,c\), respectively. Their vacuum expectations factor across the two windows precisely when the entire pairing is Gaussian at variance \(m\). One test already suffices. Take unit smearings \(bf=f,cg=g\), and the two test functions \(H_f'^2 e,H_g'^2 e\). The connected expectation of their pointwise product equals \(\int(t-m)^2\,d\mu\). Smooth disjoint unit smearings are explicitly proved to exist. This is an additional state-selection assumption, with the value of \(m\) still free.

## Pointwise order in the metric variables

Every pairing above is positive on Hermitian squares of the original tests. Positivity on all tests nonnegative at every actual configuration is stronger. The following results concern the vacuum functional \(\omega(p)=\langle Je,Jp\rangle\). If it preserves pointwise order, the same holds after multiplying a test by any Hermitian square.

* If \(E\) vanishes at a configuration and its scalar slope is nowhere zero there, every such \(\omega\) preserves the metric order. Vary the scalar by \(e^{-3t/4}w\) and rescale the metric by \(e^t\). On this common curve all negative weights decay. Each top label tends to the first variation \(I[f\sqrt v E' w]\). The inverse half-density and inverse slope allow arbitrary target profiles. Actual nonnegativity therefore passes to the reduced field at every smooth profile.
* If \(E\ge0\) and vanishes at one configuration, order holds precisely at \(m=0\). The nonnegative cubic \(B_1(B_1-1)^2\) on this image has expectation \(-2m\). The same limiting curve with zero scalar speed proves positivity of point evaluation.
* For \(E\ge c>0\), even normalized spatial symmetry alone excludes order. The test \(I[\sqrt v E+c/\sqrt v-2c]\) is nonnegative pointwise, yet has assigned value \(-2c\).

For the nonconstant quartic \(u=m_0^2\phi^2/2+k\phi^4/24\), \(k\ge0,\ m_0^2/2+k/24>0\), the classification is exact. Negative \(\Lambda\) permits every mixture because a regular scalar zero exists. At \(\Lambda=0\) only the rank-one state preserves order. Positive \(\Lambda\) permits none. These are statements about the specified algebra and ordering. They do not establish a physical time evolution, the full set of ADM observables, or a general restriction on the cosmological constant.

## Lean map

| Modules | Main theorems |
|---|---|
| HalfClassification | classification, state_gram, state_squares, residual_ordered |
| HalfClassificationRealize | realize_ae, realize_represents, realize_properties |
| HalfClassificationKernel | transition, variance_response, kernel_dichotomy, minimal_iff |
| HalfClassificationWindow, HalfClassificationCluster | disjoint_units, Window.factor, connected_eq, single_of_pair, clustering_iff, separated_pair_iff |
| HalfClassificationRay | Ray.test_limit, Ray.test_nonnegative, Ray.profile_onto |
| HalfClassificationOrder, HalfClassificationQuartic | order_of_regular_zero, order_at_nonnegative_zero, no_order_of_gap, quartic_reference, quartic_order |
