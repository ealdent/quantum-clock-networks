# A consistent family of clock histories

A translated law at each separate time does not tell us what happens when we select an outcome and measure again. The finite rotor allows genuine disturbance. On the sectors below, Lean proves that **every fixed finite list of sharp log-volume tests has a single classical joint law in the limit**.

## The experiment

At a specified log area $b$, keep the outcome $G\in S$ for a Borel set $S$. A negative result uses the complement. On the common physical space the projection is
$$
 P_N(b,S) = \mathrm{slice}_N(b)^\dagger\,1_S\,\mathrm{slice}_N(b).
$$
For $S=(c,\infty)$ this is exactly the [spectral projection](GowdyVolumeSequenceBase.lean) of the volume-clock event that crossing $c$ occurs by log area $b$.

For a list $L$ apply the projections in list order, with later operations on the left. Denote the product by $C_N(L)$. Its squared output norm is the sequential probability with ideal projective updates. A physically time-ordered protocol takes the $b$'s in time order. Other permutations compare products on the reference Hilbert space.

Let $g$ be any fixed normalized scalar initial wavefunction in the log-volume variable. Write $J_Ng$ for its inverse Fourier transform shifted to the carrier and tensored with the prepared cyclic radiation vector. Define
$$
 y(b)=3b/4+d(b),\qquad
 S_L=\{q:\ q+y(b)\in S\text{ for every }(b,S)\in L\}.
$$
Then [the selected state](GowdyVolumeSequenceLimit.lean) satisfies
$$
 \|C_N(L)J_Ng-J_N(1_{S_L}g)\|\longrightarrow 0 .
$$
In particular, the probability of the entire sequence tends to $\int_{S_L}|g(q)|^2\,dq$. This single initial random offset is common to all the readings. It is not sampled independently at each time.

## Interference and the role of the instrument

The [complex branch overlap](GowdyVolumeSequenceOverlap.lean) tends to the real number
$$
 \lim_N\langle C_N(L)J_Ng,C_N(R)J_Ng\rangle
 =\int_{S_L\cap S_R}|g(q)|^2\,dq .
$$
Branches with disjoint accepted offsets decohere. Even the selected vectors of two lists with the same accepted set approach one another. In particular repeated tests and changes of order give the same limiting vector. These statements concern unnormalized branches and do not divide by a vanishing probability.

The proof uses the [single-reading result](GowdyVolumeStrong.md) on **all** scalar inputs, including the two pieces cut out by the limiting projection. Two [wrong-outcome probabilities](GowdyVolumeSequenceError.lean) vanish. The exact orthogonal projections then approximate the required vector, and contraction controls a fixed number of compositions. Taking the adjoint of the first product reverses the order, reducing the overlap to one longer list.

[The applications](GowdyVolumeSequence.lean) cover both spatial limits at fixed field mesh and the coherent simultaneous refinements in the original chart. The products concern signed-scale projections. A projected positive-orientation experiment or an instrument with added interactions must be analyzed on its own. There is no uniform bound here for a number of observations increasing with $N$, and no claim of a classical joint law for all gravitational observables.

For the class-operator and decoherence-functional framework in a different cosmological model see [Craig and Singh, sections II and IV](https://arxiv.org/pdf/1006.3837#page=4) [[1]](https://consensus.app/papers/craig-singh-consistent-probabilities-in-wheelerdewitt-quantum/w:98606ea7-ea89-4bc9-8f87-d17f03423f31/?utm_source=chatgpt). They consider flat Wheeler–DeWitt cosmology with a scalar clock. Here the clock pair is geometric in a two-polarization vacuum reduction.
