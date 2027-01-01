# A single lasting bit forces an entire clock

[Study 26](README.md) · [Activate by reading](Reader.md) · [A resident's options](Records.md) · [Stationary alternatives](Archive.md) · [Quantitative obstruction](Pump.md) · [Noise](LatchNoise.md)

A memory starts blank. At a tick it says “written” and keeps saying so at every later tick. No one needs to count the ticks, operate the pointer again or extract a sequence of dates. **If that binary report is exact in a closed system with the same unitary step each time, the whole system necessarily contains a perfectly distinguishable clock.** Its mean energy above a lower bound times the tick interval is at least $\pi\hbar$. One bounded, time-independent Hamiltonian attains the bound, copies a choice into two memories and uses the second copy to control a lamp.

This reverses the question. We can infer an internal clock from the possibility of a durable write. The input is a proposed repeatable transformation and a fixed way to read a bit. The proof cannot explain the physical availability of that transformation. The [stationary comparison](Pump.md) says what happens if we ask an uncoupled reference to provide it.

## The necessity theorem

Take one normalized closed-system input $\psi$, a unitary $U$ and a fixed effect $0\le M\le I$ meaning “blank”. Assume
$$
\langle M\rangle_\psi=1,\qquad
\langle M\rangle_{U^n\psi}=0\qquad(n=1,2,\ldots).
$$
Readouts are marginal tests, with no reliance on prior measurements, resets, postselection or changes of detector. Include apparatus and environment in the unitary description. The assumptions concern a deterministic write of the value distinct from blank. A bit that is always zero would fail them. A mixed input with these certainties obeys the same argument on its support.

Positivity gives $M\psi=\psi$ and $MU^n\psi=0$. Thus $\langle\psi,U^n\psi\rangle=0$ for every positive $n$. Unitarity gives all integer differences. The orbit $\{\psi_j=U^j\psi:j\in\mathbb Z\}$ is orthonormal. If every input in a subspace $B$ passes, then all $U^j B$ are pairwise orthogonal even for different inputs. This follows from the same two effect identities on the entire subspace. The reducing span is unitarily equivalent to $\ell^2(\mathbb Z)\otimes B$, with $U$ the bilateral shift on the first factor and identity on the second. The equivalence sends $|j\rangle\otimes b$ to $U^jb$. The pointer need not implement this sharp clock measurement. Many different physical clocks can contain this part.

The spectrum of $U$ in any unit vector of $B$ is uniform on the circle. Its nonconstant Fourier moments vanish, and trigonometric polynomials determine a finite measure there. If $U=\exp[-i(H-E_0)T/\hbar]$ with $H\ge E_0$, the fractional part of $\lambda=(H-E_0)T/(2\pi\hbar)$ is therefore uniform. In particular
$$
(\langle H\rangle-E_0)T\ge \pi\hbar .
$$
Equality requires the uniform density on the first band $0\le\lambda\le1$ with no weight at either endpoint. No assumption of a density, continuous spectrum or clock decomposition was needed to derive this. One can test the lower bound using continuous functions of the phase alone. Take a tent equal to $x$ on $[0,1-\delta]$ and linear down to zero at 1. It is bounded by $\lambda$, and its uniform integral is $(1-\delta)/2$. Let $\delta\downarrow0$. For the distinction between date discrimination and a continuous time measurement see [TimePOVM](TimePOVM.md). The uniform spectral speed limit for a sequence of distinguishable states has a [Margolus–Levitin precedent](https://arxiv.org/pdf/quant-ph/9710043#page=6).

## One Hamiltonian, two copies and a use

Use units $T=\hbar=1$. Take a clock $L^2[0,2\pi]$, with measure $d\theta/(2\pi)$ and $H_0$ multiplication by $\theta$. The basis $|j\rangle=e^{-ij\theta}$ shifts by one under $e^{-iH_0}$. The input is the clock at 0, a freely supplied data qubit $x$, two blank memories $A,B$ and a blank lamp $L$. The data may be entangled with an untouched reference. For each integer $j$ define a unitary $G_j$ on the material factors.

| Clock sector | $G_j$, with gates applied in the written order |
| --- | --- |
| $j\le0$ | identity |
| $j=1$ | controlled flip from $x$ to $A$ |
| $j=2$ | previous action, then controlled flip from $A$ to $B$ |
| $j\ge3$ | previous actions, then controlled flip from $B$ to $L$ |

Install the single operator
$$
W=\sum_j |j\rangle\langle j|\otimes G_j,\qquad
H=W(H_0\otimes I) W^* .
$$
The orthogonal sum defines a unitary. The law is positive, bounded by $2\pi$, and independent of the clock reading and the data. At each integer $j$ the evolved state is exactly $|j\rangle\otimes G_j|\mathrm{input}\rangle$. There is no sequence of external switches in its operation. The table specifies the stationary coupling. For a basis input 1, the first memory is blank through 0, set from 1 onward, independently readable at every subsequent tick and unchanged by the remaining gates. The second memory drives the lamp. For an unknown superposition this is coherent copying of the computational basis labels, with entanglement between copies. It cannot clone arbitrary unknown states.

The mean energy is $\pi$ on every input. It is possible to start the process by an independent local operation. Include a flag with a zero idle block and the above Hamiltonian in its active block. With the flag off, the specified state is stationary. A flag flip leaves every other reduced state unchanged at that instant and starts the active law. At tick 1 the two alternatives are perfectly distinguishable on the first memory for input 1. The flip supplies energy and is not a symmetry of the full Hamiltonian. With an energy source included, the initial coherence or the rule starting that source needs its own explanation. The flag example isolates this assumption.

A fixed law can even host a list of arbitrary coherent instruments, by storing outcomes and environments in registers and using their unitary dilations in $G_j$. Feedback uses controlled operations on the retained records. The basis of dates, the initial input and the order built into this realization are choices. Sections [Branches](Branches.md) and [Distance](Distance.md) give *different* assumptions for inferring order.

## Could the reconstructed universe host this device?

On the separable flat model of [Matter](Matter.md), each energy above $2m_*$ has infinite spectral multiplicity almost everywhere. A band of width $2\pi\hbar/T$ above this threshold contains copies of the entire construction, up to a constant energy shift. Choose the material multiplicity first, then the measurable spectral frame and the unitary identification by $W$. This is an embedding with fixed global observables and possible independent inputs. It does not show these factors are available inside a fixed bounded room. It also does not realize an extra zero-energy idle copy in a vacuum of multiplicity one. A compact spatial network, short-range interactions in the date basis or a local conserved switch would be stronger conditions. In the date basis the matrix elements of the free generator even have a $1/|j-k|$ tail by integration.

## Why a tick matters

There can be no perfect written plateau extending through all real times after tick one with the same fixed detector. The positive-energy autocorrelation $F(z)=\langle\psi,e^{iz(H-E_0)/\hbar}\psi\rangle$ is analytic in the upper half-plane and continuous up to the real axis. Perfect permanence would force it to vanish on a boundary ray, hence everywhere by boundary uniqueness, contradicting $F(0)=1$. This is the mechanism of the [positive-energy localization obstruction](https://arxiv.org/abs/quant-ph/9809030). An [approximate continuous plateau](LatchNoise.md) is possible without sacrificing exact ticks.

## What was proved in Lean

[Latch](formal/Latch.lean) derives orthogonality for the complete input family, injectivity, an error inequality and the no-plateau result for the clamped analytic continuation using [Strip](formal/Strip.lean). [GridSpectrum](formal/GridSpectrum.lean) proves uniqueness of the wrapped law on all continuous tests from the moment rules using Stone–Weierstrass, and the mean bound given the tent comparisons. [LatchSwitch](formal/LatchSwitch.lean) proves the conjugated group law, the action and error split and the reversible record logic. The spectral theorem, integral tent construction, tensor-product realization and Hilbert space interpretation are written. [latch.py](checks/latch.py) diagonalizes a 13-position circular approximation on entangled inputs and checks its **reset** as well as writing and use. Finite clocks cannot pass the indefinite test.
