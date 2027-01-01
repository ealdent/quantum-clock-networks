# How a changing ground space limits the speed of a clock

The [velocity theorem](GowdyVolumeVelocity.md) rules out sustained maximal speed when the positive energy has trivial kernel for almost every area. The [maximal admissible subtraction](GowdyVolumeCost.md) violates that hypothesis at every area on a finite physical rotor. Can its zero-energy states now propagate at the maximal speed?

## A condition that allows a kernel at every point

Work in the moving chart with $P=0$. Suppose
$$
  \ker C(u)\cap\ker C(v)=\{0\}\qquad(u\ne v).
$$
Then every nonzero state has some second-component amplitude during any nondegenerate volume interval. Consequently
$$
 0<\mathrm{Re}\,\langle x,D_{ab}x\rangle < \tfrac43(b-a)\|x\|^2\qquad(a<b).
$$
Here $D_{ab}$ is the bounded log-area displacement. Even if neither endpoint mean exists, a threshold distinguishes the final log-area distribution from the initial distribution shifted by the entire allowed distance. The [statement and proof](GowdyVolumeRigid.lean) are independent of the choice of square root.

Suppose instead the second component vanished throughout the interval. Integrate the state over a shorter interval. The integral is in the generator domain, so the lower equation, followed by a [closedness argument for difference quotients](GowdyVolumeRigidKernel.lean), places the remaining wave $h_t(u)$ in $\ker C(u)$ almost everywhere for each interior $t$. The upper equation gives pure [translation](GowdyVolumeRigidMove.lean) at speed $4/3$. The [transport proof](GowdyVolumeAdvect.lean) works in $L^2$ without assuming differentiability of $h$ in either variable. Choose two interior times. Transport puts the same wave value in the kernels at two distinct log areas, forcing that wave to vanish. The argument compares just two null sets. It does not take an uncountable intersection.

## Both polarizations on a finite ring

Take the cyclic physical subspace of the [moving rotor](GowdyVolumeMoving.md) with at least three sites, at least three levels per field, nonzero second-field step and nonzero $\hbar$. Write
$$
 C_d(u)=\mathcal T_N+e^{2u}\mathcal V_N-d(u)I,\qquad
 d(u)\le\lambda(u).
$$
The [two-area theorem](GowdyVolumeTwoMinPhysical.lean) establishes trivial intersection for **every** admissible subtraction. Even different admissible subtractions at the two areas cannot produce a common zero mode.

* [Taking absolute values](GowdyVolumeMin.lean) cannot raise the kinetic energy. Cyclic averaging of the resulting ground vector is nonzero and preserves its eigenvalue, so the full and physical minima agree.
* A common ground vector at two areas would give a nonnegative simultaneous eigenvector of both terms. Its overlap with the constant vector, killed by the kinetic term, forces the kinetic eigenvalue to vanish. Then [two-step displacements](GowdyVolumeTwoMinKinetic.lean) preserve the wave. One cannot assume one-step invariance on an even field grid.
* The [mixed difference of the potential](GowdyVolumeTwoMinPotential.lean) for two neighboring displacements is nonzero. A wave invariant under those steps cannot be supported on one potential level.

This gives [strict concavity of the ground energy in squared area](GowdyVolumeTwoMin.lean) and a positive lower bound for the sum of the two subtracted forms on the unit sphere. The bound may depend on the two areas and the regulator parameters. The [clock test](GowdyVolumeRigidRotor.lean) survives maximal subtraction at each such grid. There is no assertion of a uniform gap as the grid is refined or the input scale momentum diverges.
