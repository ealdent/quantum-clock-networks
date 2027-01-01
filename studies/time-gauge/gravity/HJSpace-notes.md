# Integrated local functionals

For a local label a, take the function z ↦ avg(read z a) on the full
smooth ADM configuration space. The image of this real-linear map is
`Integrated`. Equality in that space identifies exactly the labels
with equal integrals at every configuration. Spatial divergences with
zero integral are included in the kernel.

A representative gives a candidate momentum. Its pairing with each
variation v equals the derivative at zero of the integrated function
along the actual configuration curve in direction v. Uniqueness of
the derivative and separation by all variations determine the
momentum independently of the representative and give real linearity.

`pairAt N` contracts two such momenta with the kinetic tensor at lapse N.
`shiftAt X` and `scaleAt` evaluate one momentum on the spatial shift
and uniform metric dilation. The label equations prove that each
output again belongs to the integrated image. These operations use
neither a choice of inner product on functionals nor a completion.
