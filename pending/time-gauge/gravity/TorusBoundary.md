# Can two different scales give the same clock readings?

**For the continued reduced Hamiltonian, one finite set of experiments separates a whole interval.** A reading consists of probabilities on independently prepared copies. The time variable here is the geometric logarithmic scale \(r\) of [the chosen torus gauge](LatticeDynamics.md). There is no external proper time in the experiment.

## Quantifiers and operational meaning

Fix an atlas \(u\) centered at \(s\), with branch parameter \(c\ne0\). In `ADM.Quantum.TorusAtlas.Clip.Boundary`, `full_interval` in [TorusBoundaryClock.lean](TorusBoundaryClock.lean) supplies a radius \(a>0\) common to all positive \(\hbar\) and all positive mode and shear widths. Write \(I=[s-a,s+a]\), \(A(v)\) for [the clipped anti-Wick Hamiltonian](TorusClip.md) and \(\kappa=(-4/c)/\hbar\). The evolution convention is \(i\partial_t U(s,t)=\kappa A(t)U(s,t)\).

For each frame and width there are finitely many pairs \(P=\{(p_j,x_j)\}\) of unit vectors and \(\delta>0\). Prepare \(x_j\) at \(s\), evolve to the unknown \(t\) and measure the rank-one projector on \(p_j\). Both vectors have **finite support in exactly neutral occupations**. The probability table satisfies
\[
 F_j(t)=|\langle p_j,U(s,t)x_j\rangle|^2,\qquad
 \max_{j\in P}|F_j(t)-F_j(r)|\ge\delta |t-r|
 \quad(r,t\in I).
\]
The preparation and detector list is fixed across all possible readings. It can depend on the frame. No uniform occupation ceiling, number of settings or lower bound on \(\delta\) across frames follows. The [four-quantum theorem](TorusUniversal.md) has an explicit occupation ceiling on a potentially shorter interval.

The same settings at every sufficiently large spatial cutoff give the lower bound with \(\delta/2\). With a table \(y\), keep the ideal decoder
\[
 D(y)=\inf_{v\in I} \{v+\|y-F(v)\|_\infty/\delta\}.
\]
It returns the exact \(t\) on ideal data. It may output a value outside the interval on noisy data. The uniform separation permits further projection onto \(I\) without increasing the absolute error.

## Why a recurrence is excluded

1. **The relevant mixed derivative comes from the Einstein constraints.** The 3–4–5 cosine triangle in `TorusBoundaryCross` gives \(D^3 H[p,p,q]=2e^{-3s}(-xy)\) at the center, where \(p=xp_1+yp_2\) and \(q\) is the detector wave. This follows by differentiating the solved kinetic response. The diagonal source terms vanish. Expanding in the two polarizations on each ray yields individual distinct sites \(i,j,k\) and a nonzero entry in one order. Multiplication by positive envelope factors converts to normalized coordinate directions. `signed_exists` fixes the signs on one small neighborhood by continuity of the third derivative. The same radius retains the positive shear curvature used by [the local detector](TorusUniversal.md).

2. **The phase constraint uses physical vectors.** For a profile choose signs for position and momentum in each standing wave plane and a shared unit vector per plane. Take each normalized amplitude to be \(a/2\), including both homogeneous slots. By [saturation](TorusSaturation.md) these are limits along rays of circular labels with modulus one in every slot. No infinite coherent vector with those moduli is required. [Neutral packets](TorusRay.md) on a fixed finite section concentrate after the exact translation projection. [Uniform approximation](TorusRayLimit.md) controls the exterior modes and then the packet error over a whole interval. Consequently if \(U(r,t)=z\,\mathrm{Id}\), every such profile \(d(v)\) must satisfy
\[
 z=\exp\!\left(-i\kappa\int_r^t H(d(v))\,dv\right).
\]
The order of choices matters. The packet may depend on the tolerance but is shared by all \(v\in[r,t]\).


3. **A continuous rotation removes the integer ambiguity.** At the three sites give the two incoming momenta signs \(x,y\) and the outgoing position sign \(z'\). Give the outgoing momentum sign \(w\). Set all other signs to \(+1\). Let \(G_w(x,y,z')\) be the action integral in the last display for the cosine axis. Rotate the **outgoing** axis through a half turn, moving both its position and momentum. The lifted action is continuous. Constancy of its exponential forces the real action to be constant since the winding integer is continuous and \(\kappa\ne0\). Hence scalar evolution would imply
\[
 G_{+1}(x,y,z')=G_{-1}(x,y,-z') \quad(x,y,z'\in\{-1,1\}).
\]
4. **Alternating the eight corner values gives a contradiction.** Let \(\Delta\) take the value at \(+1\) minus that at \(-1\) in each of the three arguments. On the filled box, the chosen entries vary affinely because the clip fixes the closed inner half. Three one-dimensional mean value theorems turn each instantaneous \(\Delta H\) into eight times the mixed third derivative in directions scaled by \(a/2\), evaluated somewhere inside the box. Every such value has the same strict sign, including with either value of the spectator \(w\). Integration preserves this strict sign for \(r<t\). The previous equality requires \(\Delta G_{+1}=-\Delta G_{-1}\), which is impossible. See `cube_mean`, `cube_signed`, `endpoint_signed` and `no_return`.
5. [Finite tomography](TorusTomography.md) now applies. The shear transition supplies instantaneous motion everywhere. The calculation above excludes a return common to all rays. `particles_dense` allows both launch and detector states to be chosen with finite occupation support. Individual states can still return to the same ray.

## Repetitions and calibration error

[`shots` and `cutoff_shots`](TorusBoundaryRisk.lean) use a product of actual binary experiments, \(N>0\) fresh copies per setting. Let \(B\) be the actual Hamiltonian and \(\sup_I\|B-A\|\le\varepsilon\), with unchanged \(\kappa\). For every \(\eta>0\), the observed frequency vector \(\widehat F\) satisfies
\[
 \Pr\!\left(|D(\widehat F)-t|>
 \frac{\eta+2|\kappa|\varepsilon |t-s|}{\delta}\right)
 \le \frac{|P|}{4N\eta^2}.
\]
This uses a union bound over settings and a variance estimate per setting. The event is measurable, and the same decoder applies to the continuum and approximations. No claim is made that the probe count or required sample size is practical.

## Physical scope

The nonreturn proof exploits the large-label plateau of **this continuation**. The high-occupation limit tests that part of the symbol even at fixed \(\hbar\). The theorem establishes a property of the resulting unitary quantum model. It does not show that the same timing law is forced by local general relativity. [The continuation test](TorusChoice.md) exhibits different slopes with identical local Taylor data. The phase test has a useful precedent in studying operators via their limits at infinity, for example [Fulsche and Hagger, Theorem 28 and Corollary 29](https://arxiv.org/pdf/1709.01457#page=21) on the finite-dimensional Fock base. Their Fredholm characterization is not assumed here. The finite-section construction, physical projection and time-dependent estimate are proved directly.
