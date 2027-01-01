# How much freedom is there in the radiation propagator?

[`implements_iff`](GowdyVolumeUVUnique.lean) answers this on the signed scale Hilbert space of the [polarized tower](GowdyVolumeUVSum.md). Take all unitary probes $W$ of an individual balanced pair, acting trivially elsewhere. Their required Heisenberg law is expressed in the direction
$$
 U(a,b) W_i U(a,b)^*
 = \big[\,S_i(k;a,b)\,W\,S_i(k;a,b)^*\,\big]_i .
$$
Here $S_i$ is the [single-pair evolution](GowdyVolumeUVScaleQuantum.lean) with the instantaneous zero point removed. The right side acts at each momentum. Its scalar phase cancels. Requiring the law for every such probe is a quantization assumption about the observable algebra. It is stronger than requiring it only for pair numbers.

Assume the [probe law, composition and preservation of momentum support](GowdyVolumeUVUniqueBase.lean). These imply that every implementation is exactly the tower times endpoint phases almost everywhere. The converse also holds. No continuity in time is needed. Momentum support means that a packet vanishing on a measurable set of momenta stays zero there.

1. Compose $U(0,t)$ with the inverse of the reference tower. The difference commutes with all one-pair probes.
2. In the [radiation product](GowdyVolumeUVSchur.lean), every bounded linear operator commuting with those probes is scalar. The [direct-integral argument](GowdyVolumeUVCommBlock.lean) applies this to matrix elements between scalar momentum packets. Consequently the difference maps $f\otimes v$ to $g\otimes v$ with the same $g$ for every $v$.
3. [Momentum locality and unitarity](GowdyVolumeUVPhaseField.lean) give a common unit-modulus multiplier on the vacuum line. [Density and closure](GowdyVolumeUVComm.lean) extend it to all inputs. Composition then forces the two endpoint factors.

The resulting [reversal theorem](GowdyVolumeUVUnique.lean) applies to all these implementations. No identification of the two endpoint phases, choice of vacuum energy, or assumption of differentiability across momentum was used to infer the multiplier.
