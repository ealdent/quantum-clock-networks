# The algebraic dual on the half-density ADM domain

For the definitions in [HalfDomain.lean](HalfDomain.lean) and
[HalfRepresentation.lean](HalfRepresentation.lean), write \(v=\sqrt{\det q}\).
The lapse is \(N/\sqrt v\). The tests are complex polynomials in two types
of integrated local labels.

* **Low** labels have strictly negative eigenvalue under global metric dilation.
* The other generators are \(I[f\sqrt v\,(u+2\Lambda)]\), up to equality
  of their values on all configurations, with arbitrary smooth real \(f\).

Here \(I\) is the normalized torus integral and \(u\) is the scalar
interaction. We assume a [reference](HalfProfile.lean) at which setting the
scalar constant makes \(u+2\Lambda\) a fixed nonzero constant for every
metric. The metric and scalar are free to vary in the test domain.

## Classification

In [HalfDualSolution.lean](HalfDualSolution.lean), `joint_iff_axis` and
`joint_iff` identify three equivalent requirements for a complex-linear
functional \(\ell\) on these tests.

1. It kills the image of every normal, spatial, and structure operator.
2. It kills every normal image and every spatial image for shifts \(f e_0\).
3. For some \(c\in\mathbb C\), \(\ell(p)=c\,(\operatorname{reduce}p)(0)\).

The coefficient is \(\ell(1)\). No boundedness or positivity enters the
uniqueness proof. The square-positive solutions are precisely those with
\(c\ge 0\) real, including zero. In particular all solutions annihilate
the kernel of the given Fock realization.

Writing \(e(p)=(\operatorname{reduce}p)(0)\), the unique normalized
Hermitian form solving the joint constraints in its second argument is
\[
    \eta(p,q)=\overline{e(p)}\,e(q).
\]
The diagonal is \(|e(p)|^2\), and \(e\) is onto \(\mathbb C\). Hence
the form has rank one. This is an algebraic physical quotient. In
[HalfDualBridge.lean](HalfDualBridge.lean), `weak_zero` excludes nonzero
weak solution vectors even for one nonzero lapse in the given kinematical
Hilbert space. The graph of \(e\) on the embedded tests is dense in the
product of that space and \(\mathbb C\).

## Why spatial symmetry alone kills every low insertion

`spatial_null` in [HalfDualSymmetry.lean](HalfDualSymmetry.lean) applies to
**any** complex-linear map \(J\) into a complex inner-product space with
\(\langle J D_X p,Jq\rangle=\langle Jp,J D_X q\rangle\) on the tests.
For every low \(a\) and every test \(p\), it proves \(J(I[a]p)=0\).
The more general `Stable.orthogonal` works on a polynomial domain
containing all low labels, stable under \(iD_{f e_0}\), whose generators
admit representatives with every smearing in the domain. It allows a
different linear map in each inner-product slot. The single-functional
case uses \(J=\ell\) with target \(\mathbb C\).

[HalfDualProbe.lean](HalfDualProbe.lean) represents the local variation
of a label \(a\) under the shift \(u e_0\) by \(F_a(u)\). Smearing it by
\(x\) gives exactly \(iD_{u e_0}I[xa]\). Thus freezing a shift preserves
admissibility under every smearing. For fixed smooth \(t\), set
\[
   \delta_t F(u)=F(tu)-tF(u).
\]
Every local response is killed by a finite power of \(\delta_t\), uniformly
in \(t\) and the configuration, by [HalfProbeFinite.lean](HalfProbeFinite.lean).
Choose a negative-weight representative \(a\) as in [HalfPure.lean](HalfPure.lean).
For arbitrarily large \(K\) the probed label
\(a'=a\,\partial_0^{K-2}(v^{-1}\partial_0v)\) has the same weight and
\[
   \delta_t^{K+1}F_{a'}=0,\qquad
   \delta_t^{K}F_{a'}(1)=K!\,(\partial_0t)^K a.
\]
These are exact identities from [HalfProbe.lean](HalfProbe.lean).

The spatial identity on two products is a sum of the individual shift
responses in every slot. [HalfDualWords.lean](HalfDualWords.lean) and
[HalfDualPair.lean](HalfDualPair.lean) give its exact product rule and
reduce the claim to independently smeared monomials. Linear extensions
to the ambient vector space are used only to write these expressions,
with the symmetry hypothesis used solely on the original domain.

## Finite-difference elimination

[HalfDualDifferences.lean](HalfDualDifferences.lean),
[HalfDualEliminate.lean](HalfDualEliminate.lean),
[HalfDualWard.lean](HalfDualWard.lean) and
[HalfDualPanel.lean](HalfDualPanel.lean) deal with possible coincident
smearings algebraically. For shifts \(u=t^n\), write the identity as
\(A+\sum_i B_i=0\), where \(A\) varies the distinguished slot and \(B_i\)
varies another. Let \(T\) increment \(n\), and let \(X,Y_i\) multiply the
corresponding smearing by \(t\). The operators commute. Write
\(F=T-X,\ S_i=T-Y_i,\ G_i=X-Y_i\), so \(S_i=F+G_i\).

On a fixed list of other labels choose \(r\) with \(S_i^r B_i=0\) for
every \(i\). For an index subset \(S\), put \(M_S=\prod_{i\in S}G_i\).
Descending induction on \(S\) proves that some \(M_S^m\) kills the
unvaried product after multiplying its first smearing by some power
of \(\partial_0t\). Crucially \(m\) is uniform in the first label. The
power of \(\partial_0t\) may depend on that label.

* For each \(j\notin S\), apply the induction statement at \(S\cup\{j\}\)
  after freezing the \(j\)-th response at \(n=0,\ldots,r-1\). Take a
  common exponent \(m\) over these finitely many choices. At the largest
  subset this step is empty.
* Choose the probe order \(K\ge r+m\) high enough for \(a\), then take a
  common extra power of \(\partial_0 t\) in the first smearing. The first
  \(r\) zero slices for \(M_{S\cup\{j\}}^m B_j\) propagate to all \(n\)
  by the recurrence \(S_j^r B_j=0\).
* Apply \((\prod_{i\in S}S_i)^r F^K M_S^m\) to the identity. Terms inside
  \(S\) vanish directly. Outside \(S\), both \(S_j^r\) and \(G_j^m\)
  annihilate the masked term, so \(F^K=(S_j-G_j)^K\) kills it. On the
  probed term, \(F^{K+1}A=0\) permits replacing each \(S_i\) by \(G_i\)
  after \(F^K\). The slice \(n=0\) gives the induction statement with
  exponent \(r+m\).

At the empty subset no \(G_i\) remain. Taking \(t=\sin x_0,\cos x_0\)
gives coprime powers of the two derivatives by the circle identity.
Bézout's identity removes the extra factors, proving exact vanishing.
This uses neither continuity of functionals nor separation of points
by disjoint test supports. [HalfEliminate.lean](HalfEliminate.lean)
then uses the normal equations to determine all remaining values.

These conclusions concern this ordering, lapse and test algebra. They
do not classify other domains or quantizations, furnish a time evolution,
or establish a gravitational Hilbert space with propagating degrees of
freedom.

## The smallest possible kernel on this domain

[HalfSection](HalfSection.lean) sends a cylinder polynomial \(p(h)\)
back to the metric wave \(p(\sqrt v\,(u+2\Lambda))\).
[HalfIdeal](HalfIdeal.lean) uses this right inverse to identify the
kernel of reduction with the ideal generated by all Low labels.
This is equality of subspaces of actual functions.

The two-sided argument in [HalfDualSymmetry](HalfDualSymmetry.lean)
applies the same finite-order calculation to the matrix element
\(\langle Jp,Jq\rangle\), allowing independent smearings in the two
arguments. [HalfUniversal](HalfUniversal.lean) then proves
\[
 \ker J_{\rm Gaussian}=\ker R=\mathcal I_{\rm Low}\subseteq\ker J
\]
for **every** complex linear realization into a positive inner product
space in which the spatial generators are symmetric on the tests.
In particular \(J=L R\) for a unique linear \(L\) on the cylinder
polynomials. The Gaussian realization attains the least possible
kernel. This statement concerns the kernel, with no claim of uniqueness
of the inner product. In every such realization the kinetic term,
each structure shift and every normal commutator vanish on the entire
domain. Symmetry of \(H'\) is unnecessary.

For a domain that only contains the three-normal defect waves, the
[separate tensor argument](HalfWard.md) needs much less. In particular
it does not use the high derivative probes available in the Low ideal.
