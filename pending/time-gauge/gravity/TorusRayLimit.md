# A phase test for the clipped physical evolution

Fix a clock interval in the window and a full array of unit-modulus labels \(z\).
Suppose the weakened clipped data converge to \(\mathrm{weaken}(F(v))\) as the common radius tends to infinity and the array tends jointly to \(z\) in the product topology. Assume each \(F(v)\) stays in the chart domain and the weakened profile is continuous on the interval.

1. `TorusRayLimitPacket.lean` fills omitted label slots with the original array. This is continuous. Since the section only sees retained slots, scaling the filled array and scaling only the retained slots have the same measured value. The projected coherent packet theorem then gives simultaneous concentration for all invariant section symbols having that radial limit.
2. `TorusRayLimitSection.lean` applies the construction to the actual finite energy operator. Cutoff commutes with weakening, so continuity of the reduced Hamiltonian on the compact weakened domain transports the joint limit to the finite profile energy. Norm continuity upgrades pointwise convergence along the same unit packet sequence to uniform convergence in time.
3. `TorusRayLimit.lean` chooses the cutoff first, controlling both the operator error and the classical profile energy error uniformly. It then chooses a packet inside that cutoff. Each of these three errors is at most a third of the requested tolerance. Thus `profile_residual` gives one neutral vector for the whole interval at each tolerance.

By `profile_phase`, if the exact physical propagator acts as a scalar, then that scalar must equal
\[
  \exp\!\left(-i\kappa\int_r^t H(F(v))\,dv\right)
\]
for every such profile. A pair of distinct exponentials rules out a scalar propagator. The argument requires a joint label and radius limit for the specified clipped extension. It supplies neither saturation of an arbitrary extension nor localization of the quantum state inside the unsaturated classical chart.
