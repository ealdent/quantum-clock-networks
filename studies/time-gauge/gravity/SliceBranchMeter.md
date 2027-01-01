# One shear meter on two Einstein launches

`ADM.Slice.Branch.strong` treats two homogeneous `Motion.Launch` solutions in the same atlas, scale window and shear direction j. The two initial shifted momenta p₁ ≠ p₂ need no particular order. The branch in this statement is the launch label. Both solutions have the same cosmological branch c.

## Detector

For momentum y define

    flag(y) = 2 θ(2(y−p₂)/(p₁−p₂) − 1/2) − 1,

where θ is the real smooth transition from zero to one. The slope argument reaches 3/2 at p₁ and −1/2 at p₂. The flag is exactly ±1 on neighborhoods of the respective kicks, even when p₁ < p₂. Add this flag at the real shear momentum of the selected complex label to the shear signal `max(−1, min(1, q/a))`, where q is the position in the same shear slot. Divide by two. This signal agrees with the calibrated pointer throughout the launch interval. I chose saturation at the full unit range outside that interval. This matters for the global obstruction below, since the two terms can then cancel in distant regions of phase space. The resulting continuous real symbol is bounded by one and invariant under all three spatial translations since the chosen shear slot is uncharged.

`Branch.meter a ρ j p₁ p₂ h` quantizes the symbol after dilation by √h on the full neutral Fock space. It is self-adjoint and contractive. The calibration uses a, ρ, j and the two known candidate momenta. It does not use the actual launch label, state or query time. A single anti-Wick observable combines position and momentum. No joint sharp measurement of a canonical pair is assumed.

## What converges

The classical shear momentum is continuous along each actual solution. The two plateaus therefore persist on a common interval [−D,D] of positive length. The theorem chooses D independently of frame and admissible packet families. For a valid propagation window and wave bounds, the norm residual of this meter tends uniformly to zero there on each evolving localized packet. The target values are

    +1/2 + Readout.pointer₁(t)/2,
    −1/2 + Readout.pointer₂(t)/2.

The two pointers each have modulus at most 1/4, so their encoded outputs lie in [3/8,5/8] and [−5/8,−3/8]. The gap is at least 3/4 even at different times. `SliceBranchMeterOrthogonal` uses this gap to prove that cross-branch overlaps tend uniformly to zero with both times free to vary independently, for fixed localized families and common meter width. The evolution retains the wave modes in the neutral space.

The result is local in time and semiclassical. No uniform interval or rate is asserted as the two candidate kicks merge. The h threshold may depend on the preparations. A freely chosen pair of classical launches, their quantization data and the localization hypothesis are inputs. The result by itself does not assert a joint probability law for superpositions.
