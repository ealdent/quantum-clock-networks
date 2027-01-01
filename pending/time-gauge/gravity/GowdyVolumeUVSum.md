# Polarized gravity at fixed scale momentum

A time dependent change of the metric coefficients makes the infinite product of oscillator evolutions tractable. There is still a choice of phase. Here is a choice that converges, keeps exact composition, and can be compared to the geometric volume in the original chart.

## The canonical transformation

Start with the [moving ADM one-form](GowdyVolumeMoving.md), $b=\log(LT)$ and $G=\langle\log\rho\rangle$. The momentum of $G$ is $-k$, where $k=4\pi\epsilon L$ can have either sign. Set the second polarization and its momentum to zero. Use $dx$ on the circle of length $2\pi$, with real orthonormal cosine and sine modes. In units $\hbar=1$, the homogeneous mode contributes $2\pi p_0^2/k$. For each real nonconstant mode of frequency $\nu=n+1$ the Hamiltonian is

$$
 H_\nu=\frac{2\pi}{k}(p^2+e^{2b}\nu^2 q^2).
$$

[Fourier orthogonality and differentiation](GowdyVolumeUVScaleFourier.lean) give this expression for arbitrary finite mode sets. Put $s=\sqrt{\nu}e^{b/2}$, $Q=s q$, $P=p/s$. Since $s$ is independent of $k$, this transformation leaves $G$ unchanged. The [one-form identity](GowdyVolumeUVScale.lean) keeps both $-k\,dG$ and the global Hamiltonian term $-3k/4$. In each mode

$$
 p\,dq-H_\nu\,db=P\,dQ-
 \left[\frac{2\pi\nu e^b}{k}(P^2+Q^2)+\frac{QP}{2}\right]db.
$$

The calculation retains the spatial translation constraint. Its sign depends on which direction is chosen for a translation. In these conventions the classical integral of $p q_x$ has each weight $\nu$ multiplying $Q_s P_c-Q_c P_s$.

## Quantization and the invariant sector

Use symmetric ordering of the dilation term. Subtract the instantaneous zero-point term, including its sign for negative $k$, by replacing $P^2+Q^2$ by $P^2+Q^2-1$ for each real oscillator. This is an explicit choice. Write the two oscillators in traveling modes $B_+,B_-$ with numbers $N_+,N_-$. The [coefficient identity](GowdyVolumeUVModeHamiltonian.lean) gives

$$
 H_n=\frac{w e^b}{2}(N_++N_-)
       +\frac{i}{2}(B_+^\dagger B_-^\dagger-B_+B_-),
 \qquad w=\frac{8\pi(n+1)}{k}.
$$

Here take the sector $N_+=N_-$ **for each** frequency. It lies inside the global constraint. Opposite charges at different frequencies can cancel in the global constraint, so this is a restriction. The [coefficient action](GowdyVolumeUVModePair.lean), [charge and translations](GowdyVolumeUVModeGlobal.lean) and [product propagation](GowdyVolumeUVScaleCut.lean) are checked. Conjugate symmetry of [matrix entries](GowdyVolumeUVModeAdjoint.lean) alone gives no infinite-dimensional domain theorem.

On basis vectors $|j,j\rangle$ the equation for the amplitudes is

$$
 c'_j=\tfrac12j c_{j-1}-\tfrac12(j+1)c_{j+1}-i j w e^b c_j.
$$

The first term vanishes at $j=0$. There is no maximum occupation. The [global ODE](GowdyVolumeUVOde.lean)
$u'=v/2,\ v'=u/2-i w e^b v$, $(u,v)(a)=(1,0)$ preserves $|u|^2-|v|^2=1$. The evolved vacuum has coefficients $u^{-1}(v/u)^j$, with [mean pair number](GowdyVolumeUVAmp.lean) $|v|^2$. Transport a [total family](GowdyVolumeUVDense.lean) of geometric series vectors, keeping the actual complex amplitudes. This gives a unitary on $\ell^2(\mathbb N)$ with [strong derivatives on an invariant dense span](GowdyVolumeUVLocalSpan.lean) and [the coefficient equation on every vector](GowdyVolumeUVLocal.lean). The [bridge](GowdyVolumeUVScaleQuantum.lean) checks the generator against the two traveling modes.

## Which phase survives

Write $\theta=(e^{-a}-e^{-b})/(4w)$. On each compact time interval the [two estimates](GowdyVolumeUVPhase.lean) are

$$
 |v|\le C/|w|,\qquad |e^{-i\theta}/u-1|\le C/w^2.
$$

The mean pair numbers sum at fixed $k$. The leading phase has a different behavior. For the first $J$ harmonics let

$$
 h_J=\sum_{\nu=1}^J\frac1\nu,\qquad
 \delta(a,b)=\frac{e^{-a}-e^{-b}}{32\pi}.
$$

Define the corrected local operator by multiplying by $e^{-i\theta}$. This adds $e^{-b}/(4w)$ times the identity to the Hamiltonian. The [exact relation on all inputs](GowdyVolumeUVSumCut.lean) is
$U^{\rm raw}_J=e^{i k\delta(a,b) h_J} U^{\rm corr}_J$,
where “raw” has already had the instantaneous zero point removed. Both sides use the same vacuum reference beyond the cutoff.

A [summable envelope](GowdyVolumeUVSumBound.lean) controls the complex overlaps locally uniformly. The corrected products converge strongly to a [unitary propagator](GowdyVolumeUVSumTower.lean) on the incomplete tensor product based on the vacuum $\Omega$. Composition is exact. Strong continuity holds jointly in $a,b,k$ at $k\ne0$. Only the nonconstant modes enter this tower. The zero fibre used to define signed direct integrals has no physical weight.

One estimate is especially useful when testing the direction of a clock. For $|k|\le K$, $k\ne0$, $|a|,|b|\le1$, $|b-a|\le1/m$ and $m>0$,

$$
 \left|\langle\Omega,U^{\rm corr}(k;a,b)\Omega\rangle
       -e^{-i k\delta(a,b)h_m}\right|\le C_K/m .
$$

[Short-time control](GowdyVolumeUVShort.lean) splits the first $m$ modes from the summable tail. Passing to the [infinite product](GowdyVolumeUVSum.lean) leaves no mode cutoff. Here $m$ labels the length of the time step.

## Context

[Torre's analysis](https://arxiv.org/abs/gr-qc/0508008) [[1]](https://consensus.app/papers/torre-observables-for-the-polarized-gowdy-model/w:7ac00943-e51d-47d2-891c-e8e810daa76e/?utm_source=chatgpt) concerns polarized observables. [Corichi, Cortez and Mena Marugán](https://arxiv.org/pdf/gr-qc/0603006#page=7) [[2]](https://consensus.app/papers/corichi-cortez-quantum-gowdy-t3-model-a-unitary-description/w:970243b2-2109-4ac0-b010-ba5ffe3de730/?utm_source=chatgpt) give a unitary description using a field redefinition. Compare the earlier [Fock construction](GowdyFock.md). The additional question here concerns a relative phase between different scale momenta conjugate to one geometric reading. The Lean results pertain to the specified quantization and sector. No uniqueness of the quantization, priority claim or equivalence to the interacting rotor limit follows.
