# The ordered mixed-frame probe

Import `SliceLaunchMixed` and open `ADM.Slice.Multi`. The fiber E may
be any complex normed space, and the finite family P may consist of
arbitrary bounded operators.

For the centered linear coordinate probe, the second surface derivative
is zero. Applying the outer generator i after the inner generator j
therefore differentiates the normal of frame j in the direction given
by frame i. Each product contributes −ℏ². Antisymmetrizing the lapses
with the same frame order cancels the horizontal jet terms. The
remaining response has positive sign and contains

    cross(Fⱼ,Fᵢ,z,ℓ) = −gⱼ(nⱼ,nᵢ) upⱼ(ℓ),
    ℓ = N dM − M dN.

In `gen_mixed_pair` the coefficient of that response is PᵢPⱼ. In
`raised_pair` the coefficient is Pᵢ and both frames are i, so the
normalization of the unit normal leaves just upᵢ. The unit-lapse cases
are `mixed_probe`, `gen_mixed_probe`, and `raised_probe`.

`pulse_identity` evaluates one operator bracket at the affine surface
germ realizing any common admissible jet z, using a positive sine pulse
at the origin. For nonzero ℏ, testing by any vector and real covector
identifies the ordered double sum with the raised single sum in that
coordinate. No interchange of Pᵢ and Pⱼ is made. This condition is
necessary for closure. It does not by itself prove closure on other
sections or construct a representation.
