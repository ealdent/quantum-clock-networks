# A finite readout for superpositions of scales

In the [polarized quantum model](GowdyArealHilbert.md) the orbit area is $R>0$. Use log area, with preparation label $a$ and unknown reading $b$. The experiment needs one initial reference, a known time orientation $\epsilon$ and a coupling to the log scale $\ell$. It uses the spatial mean of a gravitational field. There is no external matter clock.

## Calibration

Write $M(\ell)=2\pi e^\ell$. Starting from a unit state $X(\ell,p)$ with values in the physical radiation space, shift the mean momentum by $\epsilon B M(\ell)$, with $B>0$. This is a controlled unitary on the whole wave function. It can correlate scale and momentum even when the input factors. There is no classical estimate of the scale in this prescription.

Let $q$ be the outcome of the mean position measurement obtained by inverse Fourier transformation of $p$. [Base](GowdyArealReadoutBase.lean) and [Law](GowdyArealReadoutLaw.lean) show that the boost adds exactly $(b-a)B$ to the distribution of $q$ at $b$, relative to the unboosted distribution at the **same** $b$. The radiation operator drops out of the pointwise norm. The width of the unboosted distribution can still change with time.

[Bound](GowdyArealReadoutBound.lean) controls the estimate $a+q/B$. For compact sets of log areas and compact sets of initial vectors in Hilbert norm, given any $\delta,\eta>0$, there is $B_0>0$ such that every $B\ge B_0$ gives error at least $\delta$ with probability less than $\eta$, uniformly over both sets. The proof uses tightness of position on the compact family of propagated vectors. It allows arbitrary correlations in each vector. The entire unit sphere is outside this uniformity claim.

## What is measured

[Bin](GowdyArealBin.lean) clips to a known bound on $|b|$ and rounds down on a grid of step $\delta/2$. The bins are Borel, disjoint and exhaustive. The normalized sum over inaccurate outcomes stays below $\eta$ for sufficiently large $B$. One fixed finite alphabet suffices. Two ordered, separated compact sets can even be distinguished by a single threshold. This does not specify a laboratory implementation of the controlled preparation.

[History](GowdyArealReadoutHistory.lean) identifies the probabilities with those of projected observables in the group-averaged space. The same slice operator is used at each unknown area. The history observable at $b$ describes conditioning on that area. [Phase](GowdyArealReadoutPhase.lean) proves invariance under endpoint phase choices that depend on scale.

## Cost

[Cost](GowdyArealReadoutCost.lean) proves the exact conjugation of a log-scale translation $S_d$ by the preparation $K_B$,

$$K_{-B}S_d K_B=K_{(e^{-d}-1)B}S_d.$$

The change in the signed homogeneous Hamiltonian for log area at momentum $p$ is $Bp+\epsilon M B^2/2$. The improvement therefore allows an increasing resource and a changed state of geometry. This algebraic identity makes no finite-expectation assumption. To interpret expectations one must restrict to the corresponding domains.
