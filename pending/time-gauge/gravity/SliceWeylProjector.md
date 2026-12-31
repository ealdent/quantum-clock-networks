# Polarization sums and local tidal symbols

Import `SliceWeylProjector` and open `ADM.Slice.Tidal.Projector`. The only external
module imported directly by this proof chain is `LatticeTTBasis`. The internal
order is `SliceWeylProjectorBase`, `SliceWeylProjectorSum`,
`SliceWeylProjectorRotation`, `SliceWeylProjectorCurl`,
`SliceWeylProjectorPolynomial`, `SliceWeylProjector`.

## Polarization normalization

For real $k\in\mathbb R^3$, write $q=\sum_i k_i^2$ (`sq k`). At nonzero $k$
the vector and tensor projectors are

$$
 P_{ij}=\delta_{ij}-k_i k_j/q,\qquad
 \Pi_{ij,mn}=(P_{im}P_{jn}+P_{in}P_{jm}-P_{ij}P_{mn})/2.
$$

`piTT_tt`, `reproduce` and `piTT_trace` prove directly that every row of
$\Pi$ is transverse, symmetric and trace-free, pairs against a TT amplitude
to reproduce its indicated entry, and that the projector trace is two.
For any real orthogonal TT pair $A,B$ of squared norms two, subtract
$(A\otimes A+B\otimes B)/2$. Each diagonal entry of the difference equals
the squared norm of its row. Their sum vanishes, so every row vanishes.
This proves `completeness` and `polarized_sum` using only the TT and Gram
conditions on the tensors. `exists_pair` constructs such a pair from a
nonzero row and its normalized curl. `lattice_sum` specializes the result
to the actual `LatticeTT.pol` basis, including the factor $1/2$.

## Curl and polynomial extension

`J k` represents $k\times{}$ on real vectors. `curl k` acts on the first
tensor index and agrees on lattice modes with `LatticeTT.turn`
(`curl_lattice`). The Fourier multiplier for a spatial curl in the
$e^{ik\cdot x}$ convention also contains $i$, which is outside this
real matrix calculation. `curl_twice` gives $-q$ on TT amplitudes.
In contrast, `double_curl` gives $J\Pi J^T=q\Pi$ with one real curl on
each slot. `curlPi_skew` interchanges the two tensor slots with a minus sign.
`lattice_curl_sum` and `lattice_double_sum` give both products on the
repository polarizations.

With $D_{ij}=q\delta_{ij}-k_i k_j$, the identities `quartic_eq` and
`cubic_eq` hold for every real $k$, including zero.

$$
 q^2\Pi_{ij,mn}=(D_{im}D_{jn}+D_{in}D_{jm}-D_{ij}D_{mn})/2,
$$
$$
 q(J\Pi)_{ij,mn}=(J_{im}D_{jn}+J_{in}D_{jm}-J_{ij}D_{mn})/2 .
$$

`quartic_expand` and `cubic_expand` give explicit finite sums of coordinate
monomials with real coefficient arrays `quarticCoeff` and `cubicCoeff`.
`quartic_scale` and `cubic_scale` prove homogeneity for every real dilation.
Both weighted symbols vanish at zero. No TT basis or projector assertion
is made at the zero wave vector, where Lean totalizes division by zero.
The results concern the Fourier tensors only. Distributional propagation
and spacelike commutation require a separate argument.

Each module passed serial Lean checks with `--trust=0 -DwarningAsError=true -j2`.
The printed axiom dependencies are `propext`, `Classical.choice` and
`Quot.sound`.
