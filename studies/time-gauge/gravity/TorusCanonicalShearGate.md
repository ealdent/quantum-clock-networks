# A gravitationally controlled graph delay and a shear parity echo

Import `TorusCanonicalShearGateMovingLaunch` for all 98 checked modules, or `TorusCanonicalShearGateUniformPhase` for the main result. The namespace is `ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate`.

## What drives the detector

The physical input is a neutral carrier encoding of radiation kicked in homogeneous shear slot j. The pulse and nonlinear propagator use the actual clipped chart. The sampled operator is the evolved normalized shear, pulled back by running that propagator in reverse. On these preparations its strong limit is the pointer d(t) along the corresponding homogeneous Einstein trajectory. `Counter.Ray.metric` and `Counter.Ray.einstein` identify the metric reading and curvature assumptions. The time, kick magnitude and trajectory never supply a lookup table of limiting pointer values to the detector.

`Response.translates` and `Regraph.slide_ideal` use this operator to control a radiative time translation. Conjugating a graph pulse displaces the graph by the constant height ℓd(t). The reference stays fixed. `Synthesis.digital_graph` transfers the two ordered pulses and their relative phase to the port probability for compact inputs. The fixed mask, gain, reference and encoding remain prescribed. The finite energy gate counts the encoded signal occupations and excludes the reference energy. This is a controlled measurement protocol with coherent forward and inverse access to evolution for the same duration. It does not derive a dynamical metric for the tidal field or an arbitrary graph shape.

The product coupling is the symmetric Jordan product. A splitter and four individual controlled kicks repeated k² times simulate it, with operator error at most a polynomial in the bounded generator norms divided by k on the prepared splitter input. The resulting circuit uses an actual shear query and finite radiative kicks.

## Interference check

`Synthesis.every_kick` supplies a common atlas and window for any fixed nonzero branch and all sufficiently small nonzero kicks. The two inputs have the same radiation, including the six-graviton reserve, and opposite shear momenta. Parity on the actual homogeneous oscillator exchanges them. The coherent preparation uses the unitary (I + i parity)/√2. Before interrogation its parity score agrees exactly with every classical mixture of the arms. After interrogation the score differs from every such mixture by more than rise·|t|/8. The two individual port probabilities differ by more than rise·|t|/4. Here rise is half the absolute difference of the initial pointer derivatives. `Synthesis.reflected_phases` also tracks the complete phase dependence. The single-arm limit is (1 + sin(sin d))/2.

For fixed kick and positive minimum elapsed magnitude, the bounds hold uniformly on the resulting common segment away from zero. Choose the occupation cutoff first, then the simulation length, then the finite carrier section, then sufficiently small positive Planck parameter. Settings omit the unknown kick, but the proved resource thresholds may depend on it. The last three files prove a common classical family and localization for converging kicks on individual finite occupations. Uniform finite resource thresholds on a continuum of kick magnitudes remain open here.

Each module was checked individually with Lean -j2 --trust=0 -DwarningAsError=true and printed axiom dependencies.
