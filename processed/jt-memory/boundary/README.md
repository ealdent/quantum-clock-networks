# Can the brane carry its own interference signal?

**Yes for a particular gravitationally dressed quantum bit. No for all reports conserving the isolated observer's rest energy in this additive model.** The positive answer uses an extension of Jackiw–Teitelboim (JT) gravity with a dynamical end-of-the-world brane, a timelike boundary of space. Two independent internal degrees of freedom add to the mass of the same brane. Their only interaction in this model comes from gravity. The stationary equations give a nonfactorizing phase and an exact **65%** comparison at fixed total energy. The observer uses a correlated, locally maximally mixed memory. Access to its phase across different masses is the crucial extra assumption.

This studies a different marker from the bulk scalar in the [fixed-region problem](../../jt-autonomy/README.md). It does not establish a closed-universe detector, an autonomous manufacture of a classical report, or a distinction between literal collapse and hidden loss of coherence. The ordinary brane with a single tension cannot do this.

## 1. Dynamical boundary and one extra physical assumption

Use [Gao, Jafferis and Kolchmeyer, §2, Eqs. (2.1)–(2.4)](https://arxiv.org/pdf/2104.01184#page=7) for a single brane of tension $m>0$ and one asymptotically nearly anti-de Sitter boundary. Work in their units, fixed topology, with no matter in the interior. The brane is a geodesic with outward derivative $n\cdot\nabla\Phi=m$ of the dilaton $\Phi$. [Equations (2.31)–(2.40)](https://arxiv.org/pdf/2104.01184#page=11) give a reduced energy $E=k^2/(2\phi_b)$ with $k>0$ and a stationary equation in renormalized geodesic length $L$,

$$
H_m f = k^2 f,\qquad H_m=-\partial_L^2+4me^{-L}+4e^{-2L}.
$$

Their derivation uses a boundary time coordinate and a specific slicing. Here we take **only a single energy fiber**, or an integral of such comparisons. The relationship between the two spatial momentum signs is a property of one stationary solution. There is no observation time, switching function, time origin, or selected duration. A Lorentzian spacetime and an asymptotic boundary are physical inputs. In particular this construction does not derive causality.

**Extension.** Replace the tension by $m=m_0+4 n_A+3 n_M$ with $n_A,n_M\in\{0,1\}$ the excitation numbers of two independent brane spins. This is the usual rest-energy coupling for an internal Hamiltonian. In a parametrized worldline description the spin contribution has the form
$$
i\langle\chi|d\chi\rangle - \langle\chi|\widehat m|\chi\rangle \sqrt{-g_{ab}dX^a dX^b}.
$$
The differential is taken along the brane. No lapse profile is prescribed. In quantizing we use the **operator** $\widehat m$ sector by sector, without substituting its ensemble mean in the gravitational equation. The rest-energy term varies as brane tension. Since the sectors never mix in this action, each has exactly the single-tension gravitational dynamics. We postulate the coherent direct sum of the four reduced theories with a common $L$ representation, the same endpoint phase convention, and the same definition of spin axes at both ends. This is a quantization choice for the new matter degrees of freedom. The cited paper does not derive an observer with coherent superpositions of tensions. A classical mixture of distinct boundary conditions would fail. No term proportional to $n_A n_M$ has been inserted.

### A local geometric label for the comparison

Put $B=\Phi|_{\rm brane}$. Along a unit spacelike geodesic orthogonal to the brane into the bulk, $\Phi''=\Phi$ by the vacuum JT equation, with data $B,-m$. Thus at bare length $\ell$ the cutoff value is $A=B\cosh\ell-m\sinh\ell$. From $L=\lim(\ell-\log A)$ one gets
$$
U=B-n\cdot\nabla\Phi=B-m=2e^{-L},\qquad k^2=P^2+B^2-m^2=P^2+2mU+U^2 .
$$
Classically $P$ equals the tangential derivative of the brane dilaton up to sign convention. This follows from the invariant $\Phi^2-(\nabla\Phi)^2=k^2$ and the canonical length momentum in Eq. (2.36). Thus the comparison surfaces $U=\text{constant}$ admit a local description on the brane. The two branches can be exchanged. The brane is included in the constraints and the geometry differs between sectors. At fixed $U$, changing $m$ by $d$ changes the reduced energy by $dU/\phi_b$, exactly the derivative expected from proper-length coupling. Indeed along a classical branch $|dB/d\tau|=|P|$ and $|dL/du|=|P|/\phi_b$ in boundary coordinate $u$, so $|d\tau/du|=U/\phi_b$ away from the turn. This is a consistency check only. No elapsed proper time enters the calculation.

## 2. Exact stationary reflection without a prescribed gate

Write $a=m+1/2$. Define $D_a=-\partial_L+a+U$. Since $U'=-U$,
$$
D_a^\dagger D_a=H_m+a^2,\qquad
D_aD_a^\dagger=H_{m+1}+a^2,\qquad H_{m+1}D_a=D_a H_m .
$$
Take the real wall solution decaying at $L\to-\infty$ and normalize its two asymptotic coefficients at $L\to+\infty$ as $e^{-ikL}+R_m e^{ikL}$ up to a common factor. Existence follows also from the Whittaker solution in Eq. (2.40). Integrability of the potential on the right gives plane-wave asymptotics with differentiated expansion. The conserved Wronskian implies $|R_m|=1$. Applying $D_a$ preserves wall decay, gives a nonzero solution because $k^2+a^2>0$, and multiplies the two plane waves by $a+ik,a-ik$. Consequently
$$
R_{m+1}/R_m=(a-ik)/(a+ik).
$$
For marker value $j$ the relative memory phase is therefore
$$
q_j=\frac{R_{m_0+4j+3}}{R_{m_0+4j}}
=\frac{F(y+4j,-ik)}{F(y+4j,ik)},\quad
F(y,z)=(y-1+z)(y+z)(y+1+z),\quad y=m_0+3/2.
$$
Take
$$
y=(1+\sqrt{10})/2,\qquad k_*^2=3y^2-1,\qquad m_0=y-3/2>0.
$$
Then $3k_*^2=(y+4)^2-1$. Expanding $F$ shows that $F(y,ik_*)$ is real and $F(y+4,ik_*)$ purely imaginary. Neither vanishes. Thus **$q_0=1$ and $q_1=-1$**. These are fixed by masses and energy, without tuning a duration. The cross ratio $q_1/q_0$ is unchanged by any common propagation phase or independent row and column phases. A product of independent spin rotations cannot produce this diagonal matrix. A physical extra memory-axis rotation could still obscure the particular $X_M$ report. No compensation is used here.

A sign convention for the two branches replaces $R$ by $R^{-1}$. The real parts below are unchanged. Free length propagation multiplies every channel by the same phase at fixed $k$, which cancels. An arbitrary sector-dependent redefinition of what counts as the *same* spin basis on the two branches is outside these assumptions. In particular imposing a separate comparison at equal elapsed brane proper time in each sector would remove the mechanism. That comparison changes the geometric anchor.

## 3. Same memory, no blank state

Use Pauli matrices $Z=1-2n$ and $X$ exchanging the levels. In the minus-momentum description take
$$
\rho=(I+cZ_A X_M+b X_A X_M)/4,\qquad b=c=3/5,\qquad
\rho'=(\rho+X_A\rho X_A)/2 .
$$
The two traceless terms anticommute and square to identity. The eigenvalues are $(1\pm\sqrt{b^2+c^2})/4$, both strictly positive. Both local states are exactly $I/2$ and the old $X_M$ predicts $X_A$ with probability $4/5$. The unread marker projection removes only $c$. It preserves the entire distribution of rest masses and the fixed total energy. The marker is an internal spin, not an absolute geometric clock.

The stationary matching between branch coefficients is $S=\operatorname{diag}(R_{m_0+4j+3l})_{j,l}$. In the other branch the same $X_M$ has mean $c(\Re q_0-\Re q_1)/2$ versus zero. This follows by tracing over $A$, since its two conditional contributions are $(I\pm cX_M)/4$. With equal priors guess coherent on plus. The score is
$$
P=\tfrac12+\tfrac c8(\Re q_0-\Re q_1)=\tfrac{13}{20}
$$
at resonance. This saturates even the joint binary optimum since $\|\rho-\rho'\|_1=c$. Information is redistributed reversibly. A disjoint projection in the **same** branch as the readout is invisible by partial trace. The relative placement of the two observables matters. If the unobserved choice of source branch is fair and the report branch independently fair, half the comparisons are coincident, giving $23/40$ at resonance. This symmetrization uses no label for which branch is earlier.

The [previous marker source](../../jt-autonomy/boundary/README.md) with difference $cZ_A I_M/4$ remains completely blind for this mechanism. Its difference commutes with the diagonal scattering and vanishes on tracing $A$. A coherent *joint* correlation of the right kind is a resource.

## 4. Finite geometric cuts and normalizable packets

One need not evaluate at an infinitely long slice. On a cut $U>0$ put $z=ik$ and for each real wall solution form
$$
C_m(L)=\frac{zf+f'}{zf-f'},\qquad |C_m|=1 .
$$
The denominator cannot vanish because $f$ and $f'$ never vanish together. These are the two local flux coefficients in the common $\pm k$ basis of value and normal derivative. This is a specified comparison convention at a finite cut, not an assertion that both branches are simultaneously measured. More precisely, at each energy the two maps from a solution to $(zf\pm f')/(2z)$ on each mass channel are invertible scalars. Their unitary polar parts give two isometric identifications of the physical spin space with the same four-dimensional coefficient space. The ratio is exactly $C_m$. Pulling back $I\otimes X$ through either identification gives a bounded relational observable on stationary solutions. It preserves $k$, and thus commutes with boundary energy. It changes the accompanying geometry across mass sectors. A bare spin flip at fixed geometry generally fails the constraint.

Differentiating the quotient using $f''=(z^2+V_m)f$ with $V_m=2mU+U^2$ gives
$$
C_m'=2ik C_m+\frac{V_m}{2ik}(1+C_m)^2,\qquad
|e^{-2ikL}C_m(L)-R_m|\le \frac{2}{k}(2mU+U^2/2).
$$
The estimate integrates the derivative to $+\infty$ and uses $|1+C_m|\le2$. The free phase is common to all masses. For $U\le 1/100$ and $k>3$ the change in either memory ratio is bounded by $4(16U+U^2/2)/k\le 11/50$ since all four masses are below 8. This controls all smaller $U$ with no timing window.

Each step factor $(a-ik)/(a+ik)$ has derivative of modulus $2a/(a^2+k^2)\le2/a$. Summing three bounds gives $|dq_j/dk|<4$ since the smallest $a>1$. For $|k-k_*|\le 1/50$ the additional error is at most $2/25$. Thus the two finite-cut unit phases are within $3/10$ of $+1,-1$ respectively. The identity $|w-1|^2=2(1-\Re w)$ on the unit circle gives
$$
P\ge 13/20-(3/5)(3/10)^2/8=2573/4000=64.325\%.
$$
This holds pointwise for a source defined in the chosen cut's minus coefficient space. Hence it also holds for any normalizable packet in this band with the stated spin state conditional on $k$. Off-diagonal energy coherences drop out of these energy-preserving reports. No energy eigenvector needs normalization in the full continuous spectrum. The polar identification fixes a dressed phase convention. It does not derive the hardware that can implement it.

## 5. The obstruction to reading it from inside

There are three levels of access.

1. **Gravitationally dressed spin.** The spectral pullback above defines a gauge-compatible observable of the reduced model at a locus with a local classical definition. The signal is present in this observable of the existing spin, with no switched interaction. This assumes a common coherent spin frame across brane masses. A local classical definition of $U$ alone does not prove that an observer can implement the polar maps or distinguish spatial momentum signs.
2. **Isolated additive observer.** Include every finite internal reference and pointer in $M$ with arbitrary self-Hamiltonian $h_M$ contributing to the mass as $m_0+h_A+h_M$. At fixed $k$, $S$ is a scalar function of this sum, even for degenerate eigenspaces. Every report $I\otimes E$ with $[E,h_M]=0$ commutes with $S$. Its branch pullback is exactly $I\otimes E$. Every trace-preserving marker operation is then invisible in this report, for *all* preexisting correlations. This includes measuring relative phases within degenerate energy spaces, or processing the report by an internal unitary conserving $h_M$ and then reading an energy-compatible pointer. Adding an isolated reference with the same universal coupling cannot unlock the phase. Likewise a marker projection commuting with $h_A$ is invisible to **every** memory-only report, because it commutes with both $S$ and $I\otimes E$.
3. **Superselected tension.** If different brane tensions label separate theories with no off-diagonal observables, the positive comparison is inadmissible. Even granting a formal extension to both alternatives, restricting them to the mass-diagonal algebra here erases the difference. In particular an equal-tension flavor degeneracy gives no relative rotation.

The first case exhibits genuine transfer to a quantum phase defined relationally. The second rules out converting it into a stable, rest-energy-compatible population by this observer model alone. A strictly internal detector would need an additional physical mechanism involving the geometry, or another nonuniversal coupling, that implements such a report while respecting the full constraints. No such apparatus follows from simply assigning the brane a nondegenerate internal energy. This is a substantive remaining gap.

## Checks

[Morse.lean](Morse.lean) verifies 20 algebraic reductions, including the differential intertwiner on jets, the complex double resonance with nonzero denominators, the finite-cut quotient identity, numerical bounds and two commutation arguments. [check.py](check.py) tests 960 exact Gaussian-rational phase and reduced-matrix comparisons for both sources and both signs. The physical reduction, coherent sum assumption, differential asymptotics, continuum estimates, spectral identification and measurement interpretation are written arguments. No claim of novelty is made.
