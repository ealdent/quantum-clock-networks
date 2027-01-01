# Vacuum to three particles in a finite TT chart

Import `ScaleTTTriple` and open `ADM.Quantum.ScaleTT`. The theorem
`exists_triple_matrix_ne_zero b u h x p hp hc` gives
`∃ μ : Occ S, μ.card = 3 ∧ matrix b u r μ 0 ≠ 0`. The incoming state is the vacuum.
The three outgoing modes can repeat.

The hypotheses are that the chart contains `(r,0,0)`, that
\(p_{ij}=b.\mathrm{width}(i)^2 x_{ij}\), and that \(K+C\ne0\), where

\[
 A=\mathrm{field}(x),\qquad B=\mathrm{field}(p),\qquad
 K=\mathrm{kineticCubic}(A,\mathrm{dual}(r,B)),\qquad
 C=\mathrm{curvatureCubic}(A).
\]

## Exact coefficient

The stronger result `triple_matrix_contraction b u h x p hp` holds even when
\(K+C=0\). Write \(z=\) `b.metricDirection x`, with the plus sign for `true`,

\[
 z_{i,\pm}=\frac{b.\mathrm{width}(i)}{2b.\mathrm{unit}}
                 (x_{i0}\pm \mathrm{i}x_{i1}).
\]

For the multiset \(\mu=[i,j,k]\), let \(W(\mu)=\sqrt{\prod_a \mu(a)!}\) and
\(M_{\mu,0}=\) `matrix b u r μ 0`. Then

\[
 \sum_{i,j,k}\overline{z_i}\,\overline{z_j}\,\overline{z_k}\,
 W([i,j,k]) M_{[i,j,k],0}=-\frac34 e^r(K+C).
\]

The sum runs over **ordered** triples in `Mode S`. The weight converts each
normalized entry back to its creation jet. Repeated modes retain their
factorial normalization, and the sum has no extra permutation divisor.

## Proof

1. `ScaleTTTripleRay` and `ScaleTTTripleKernel` identify the diagonal third
   derivative \(T(d)\) of the exact kernel at the origin. A ray decoding to
   \((0,y,q)\) has the local form \(t^2 a(t)\). Applying `dslope` at zero
   twice removes one factor of \(t\) each time and shifts the series by two
   terms. Hence \(T(d)=6a'(0)\). The exponential factor \(\exp(t^2\,\mathrm{radial}(d))\)
   has value one and derivative zero at zero. Thus \(a'(0)\) equals the
   chart cubic evaluated on the two fields of \(y,q\).
2. `ScaleTTTripleFrame` decodes \(v=(0,z)\) and \(w=(0,\mathrm{i}z)\) to
   \((0,x,0)\) and \((0,0,p)\). The kinetic cubic is even in momentum.
   Consequently \(T(v)=-6e^r C\), \(T(w)=0\), and
   \(T(v+w)=T(v-w)=6e^r(K-C)\).
3. `ScaleTTTriplePolar` expands \((D_v+\mathrm{i}D_w)^3\) using real
   Fréchet derivatives. The four rays give
   \[
    2T(v)-\tfrac12(T(v+w)+T(v-w))
      +\mathrm{i}\bigl(\tfrac12(T(v+w)-T(v-w))-2T(w)\bigr)
      =-6e^r(K+C).
   \]
4. `ScaleTTTripleJets` proves
   \(D_v+\mathrm{i}D_w=2\sum_i \overline{z_i}\,\partial_{\bar z_i}\).
   Cubing yields eight times the ordered sum. Jet permutation invariance
   permits the occupation multiset representation. In `ScaleTTTriple`,
   division by eight gives the displayed coefficient. If \(K+C\ne0\),
   one summand, and hence one matrix element, is nonzero.

This is a sufficient condition for a finite chart. Selecting a charge sector
and establishing the nonzero hypothesis for a particular example are separate
steps.
