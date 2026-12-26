# Does the interval enforce a Schrödinger law?

[Study 26](README.md) · [Local clock](LocalClock.md) · [Signed reconstruction](Directional.md) · [Finitely many cuts](ControlError.md)

A single stationary history can always be described in a basis chosen to make it simple. Here the test is whether a **fixed physical device**, applied on successively larger parts of the clock, produces a consistent evolution between the same input and output frames. No gate sequence is given. The controls are static alternatives. Testing them requires access to different experimental settings.

## 1. What must be kept fixed

Take the sharp system of [LocalClock](LocalClock.md) on $[0,1]$ with $\operatorname{rank}A=\operatorname{rank}B=\dim E=r$. Write $D_0$ for the bare law. One may instead obtain this system from [Directional](Directional.md) with equal lengths normalized to one. In that case a multiplication coordinate on the reconstructed pair of components extends by a constant on the orthogonal complement. More general extensions on unused modes are allowed if they obey the same commutator criterion. Fix one admissible coordinate $X$ throughout.

Let $T=T^\dagger$ be any bounded operator commuting with $X$, with $\|T\|\le M$. This is the locality assumption on the intervention. It can act on more than the two visible components. Define
$$
D_j=D_0+\mathbf1_{\{X<j\}}T \quad(0<j<1),\qquad D_1=D_0+T.
$$
The endpoint conventions include the left atom for $j>0$, the right atom only at $j=1$. All these self-adjoint operators have the same domain and the same $\Gamma=[D_0,X]$. For each tested $j$ including $0,1$, require

* kernel dimension $r$ and all nonzero absolute frequencies at least $\sigma$,
* the same two detector probabilities $aI,bI$ on that kernel, with $b=(1-a)/(1+a\sinh^2\sigma)$.

At each setting align the isometric kernel map $W_j$ at the left end. There are fixed isometries $I_A,I_B$ onto the detector spaces and unitaries $U_j$ on $E$ such that
$$
AW_j=\sqrt a\, I_A,\qquad BW_j=\sqrt b\, I_B U_j,\qquad U_0=I.
$$
Full rank makes this possible. The observable $U_j$ can be inferred from the ground pole with phase-sensitive access. No intermediate state equality, transport equation, absence of reflection, or unitary form of $T$ is part of the test.

**Conclusion for a dense set of tested cuts.** On the two bare components $(\Phi_0,\Psi_0)$ of [LocalClock](LocalClock.md), $T$ has to be
$$
T=i\Gamma V,\qquad
V=iK,\qquad
K=\tfrac12(\Phi_0^\dagger T\Psi_0-\Psi_0^\dagger T\Phi_0)_{\rm int}. \tag{1}
$$
These are pointwise matrix multipliers in the open interval. $K$ is skew-adjoint, $V=V^\dagger$, $\|V(x)\|\le M$ almost everywhere. The same $V$ acts on each component. The coupling vanishes on the two atoms and preserves this whole sector. The relative state is
$$
W_1 u=\Phi_0[Z(\cdot)u],\qquad Z(0)=I,\qquad
i Z'(x)=V(x)Z(x),\qquad Z(j)=U_j. \tag{2}
$$
The derivative is weak and the solution is absolutely continuous. Thus a stationary constraint and the cut tests impose a Schrödinger equation for *relative amplitudes* with a generator computable from the bare system and the control. The conclusion includes noncommuting controls. Replacing $x$ by $t=Lx$ divides the generator by $L$. A physical value of $L$ requires a calibration.

## 2. A local change cannot change the prefix

Suppose two such laws agree below an interior cut $j$. Their difference $T'$ is a bounded local operator supported on $X\ge j$. For $L=j D$ and $\widetilde L=j\widetilde D=L+S$, use $G=e^{nX/j}$, $s=j\sigma$, $\beta=n+s+2$, $\lambda^2=\beta^2-s^2\ge n^2+\beta$. On the support of $S$, $G\ge e^n$. Put $m=\|S\|$.

For $u$ at the left end, $y=(L^2+\lambda^2)^{-1}u$. The weighted estimate of [LocalClock §2](LocalClock.md), including its positive term, gives
$$
\beta\|Gy\|\le\|u\|,\qquad
\|LGy\|^2\le\|Gy\|\,\|u\|,\qquad
\|GLy\|\le2\|u\|.
$$
In the last step $GLy=LGy-n\Gamma Gy$. Therefore $\|Sy\|\le m e^{-n}\|u\|/\beta$ and $\|SLy\|\le2m e^{-n}\|u\|$.

Let $\tilde y=(\widetilde L^2+\lambda^2)^{-1}u$ and $z=\tilde y-y$. Subtract the two **form** equations and test against $z$. In real parts,
$$
\|\widetilde Lz\|^2+\lambda^2\|z\|^2
=-\operatorname{Re}\langle \widetilde Lz,Sy\rangle
 -\operatorname{Re}\langle z,SLy\rangle .
$$
This uses only a common first-order domain. No derivative of the cutoff is taken. With $R=m e^{-n}\|u\|$, the right side is bounded by $\|\widetilde Lz\|R/\beta+2\|z\|R$. Young's inequality and $\lambda^2\ge\beta\ge1$ give $\beta\|z\|\le3R$.

Apply the signed support argument to the **difference** of the two smoothed responses against every target vector. The cosine filters of $D^2-\sigma^2$ and $\widetilde D^2-\sigma^2$ applied to $u$ agree through parameter $j$. At equality the filtered inputs, divided by the known $R(x)$ of [Continuum](Continuum.md), are precisely the occupied prefixes. Reflection gives the same result for a suffix starting with a common right frame. This argument applies even with other degrees of freedom invisible to the bare end detectors.

For $D_j,D_1$ the left interval is common. For $D_j,D_0$ the right interval is common after aligning their right frames. Consequently
$$
\mathbf1_{\{X<j\}} W_j=\mathbf1_{\{X<j\}}W_1,\qquad
\mathbf1_{\{X>j\}} W_j=\mathbf1_{\{X>j\}}W_0 U_j . \tag{3}
$$
The internal cut carries no mass in these states. The statement compares physical vectors in the same Hilbert space. In general an equality of probabilities would be insufficient.


## 3. Why a cut forces agreement

Each tested law has isometries $\Phi_j,\Psi_j$ from the same spaces $\mathcal U,\mathcal J$, intertwining multiplication by position with $X$, and $W_j v=\Phi_j v$ for constant $v$. We use the complex inner product, linear in its second argument.

The operator $\Phi_0^\dagger\Phi_1$ on $\mathcal U$ commutes with all position projections, so it is multiplication by a matrix contraction $Z(x)$. To see this, apply it to each constant basis vector, then to indicators times those vectors. Testing the norm on indicators bounds the matrix almost everywhere, by first using a countable dense set of vectors. The same argument gives all mixed matrices below. Moreover
$$
\Psi_0^\dagger\Psi_1=Z_{\rm int}
$$
since both second frames are obtained by applying the same $\Gamma$ to the interior parts of the first frames and $\Gamma^\dagger\Gamma$ is the identity there. The other two cross terms between first and second components need not vanish.

The column function $\Phi_0^\dagger W_1$ equals $Z$ and belongs to $\operatorname{dom} Q$. Indeed $W_1$ belongs to the common domain, the bare pair reduces $D_0$, and its first component must belong to that derivative domain. In one dimension this gives a continuous representative including **both** atomic trace values $Z(0)=I$, $Z(1)=U_1$. The same is true of every $\Phi_0^\dagger W_j$. Equation (3) makes the latter equal to $Z$ on the left and the constant $U_j$ on the right. Both sides have positive density up to the join. Continuity forces
$$
Z(j)=U_j \quad\text{at every tested cut.} \tag{4}
$$

With dense cuts, $Z$ is unitary everywhere. Since $\Phi_0,\Phi_1$ are isometries, equality of norms in the projection gives $\Phi_1=\Phi_0 Z$ and $\Psi_1=\Psi_0 Z_{\rm int}$. In particular the entire controlled state, in the *bare* coordinates, has no unobserved component.

## 4. Recovering the generator

Project $D_0W_1=-T W_1$ onto the bare second component, and $D_1W_0=T W_0$ onto the controlled second component. Since $\Phi_1^\dagger\Phi_0$ is multiplication by $Z^\dagger$, one obtains even with finitely many cuts
$$
Z'=-\Psi_0^\dagger T\Phi_1,\qquad
(Z^\dagger)'=\Psi_1^\dagger T\Phi_0,\qquad
Z'=\Phi_0^\dagger T\Psi_1. \tag{5}
$$
These equalities hold between the interior matrix functions almost everywhere. Adding the two formulas for $Z'$ with dense cuts gives $Z'=KZ$. In particular $Z$ is Lipschitz. Applying $D_1\Phi_1 f=\Psi_1 Qf$ to constant inputs gives $T\Phi_0 Z=-\Psi_0 Z'$, including zero output at the atoms. Applying $D_1\Psi_1 h=\Phi_1 Q^\dagger h$ gives $T\Psi_0 Z=\Phi_0\iota Z'$ on the interior. The trace terms cancel. Extend by position tests and density to get (1) on the entire bare pair. This proves (2).

**Converse.** Take any bounded measurable Hermitian matrix function $V$. Set $K=-iV$, $T=i\Gamma V$ on a bare pair and zero elsewhere. The integral equation $Z(x)=I+\int_0^x K(y)Z(y)\,dy$ has a unique absolutely continuous solution by the iterated integral series, bounded termwise by $(Mx)^n/n!$. The derivative of $Z^\dagger Z$ is zero, so the solution is unitary. Use $Z(\min(x,j))$ on each component to define a unitary multiplier. It preserves both domains, including the atom traces, and conjugates $D_0$ to $D_j$ by the product rule. All tests hold. For piecewise constant $V$, the recovered map is a product of exponentials with the earliest factor on the right. No time ordering of operators was supplied as evidence.

**Identifiability.** Equation (1) uses the prescribed device in the frame fixed by the bare clock and the end detectors. It is stronger than defining $V=iZ' Z^\dagger$ after seeing the answer. A time-dependent change of frame would change the comparison. A simultaneous constant change of input basis only conjugates the reconstructed matrices. The argument does not explain why a universe should be extremal, how to implement unrestricted settings internally, or why one end should count as the past. A control superposition and its records are further physical structure.

For finite cuts a visible state can lose amplitude and regain it with a different phase. [ControlError](ControlError.md) gives the optimal angle bound and a stationary example. The proof here uses ordinary unbounded operator and Sobolev facts. See the formal scope below for the parts verified independently.


## 5. Formal scope

* [Screen](formal/Screen.lean), [FormChange](formal/FormChange.lean), [Offsite](formal/Offsite.lean) and [CommonPrefix](formal/CommonPrefix.lean) check §2 from the weighted product rule, support estimate for $S$ and weak resolvent equations. `common_vector` gives equality against every vector. The conversion of that result into (3) uses the spectral identification in [LocalClock](LocalClock.md).
* [FrameLeak](formal/FrameLeak.lean) verifies skewness, cancellation and the missing-norm inequality below. [Joins](formal/Joins.lean) proves agreement at the seam from continuous restrictions, extension from dense tests, exact frame matching and the differential equation for differentiable overlaps.
* One can use the pointwise frames in the proofs without assuming a particular multiplicity space for $X$. For each open-interval position test $P$, form the Gram matrices of the four sets of columns of $\Phi_0,\Phi_1,\Psi_0,\Psi_1$ restricted by $P$ and also their matrix elements with $T$. These are bounded matrix densities relative to $\nu$, by the multiplier argument. Call the densities $G,H$. Almost everywhere $G\ge0$, $-MG\le H\le MG$, as follows by testing a countable dense set of coefficients and using locality of $T$. Quotient by $\ker G$ with inner product $G$ to obtain four isometric frames and the compressed self-adjoint operator defined by $H$ on their span. Realification gives precisely the inner products used in Lean. This construction, the block-domain argument, the almost-everywhere extension and the converse are written proofs.
