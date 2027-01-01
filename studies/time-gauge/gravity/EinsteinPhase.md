# Critical cone test for two endpoint phases

Import `EinsteinPhase` and use `ADM.Quantum.HJ.TensorCubic.Shell.phase_test`.
For distinct conformal times and coefficients A and B not both zero, it
chooses a fixed positive threshold δ before the family F, lower bound C
and cutoff R are specified. The critical bound C/S³ need only hold on the
stated balanced, large-vertex channels where the endpoint difference has
modulus at least δ.

* `EinsteinPhasePair` chooses a uniform bound for pairs of frequencies.
  With D large, all steps d in [1/(3D), 4/D] put both step angles strictly
  between −π and π. The step phases differ and their distance has a
  positive minimum. Subtracting the two endpoint expressions after rotating
  the first by the s-phase eliminates B. If A vanishes, the modulus is ‖B‖.
* `EinsteinPhaseStep` and `EinsteinPhaseLattice` put n⁶ pairs in the open
  Einstein cone at scale Dn. The first input's third coordinate is n + 2i
  or n + 2i + 1. The difference of squared lengths bounds the total
  frequency step in the required interval. Either choice recovers i.
* `EinsteinPhaseGrid` selects a passing frequency in each pair and then a
  polarization. The disjoint frequency bands give distinct supports.
  `EinsteinPhase` uses S ≤ 14Dn to bound the squared mass of each selected
  shell below by (C/(14D)³)². Such a shell can avoid any finite set, which
  contradicts summability.

The phase condition holds on the selected channels. No claim about every
frequency in the cone, or about equidistribution of the phases, is needed.
