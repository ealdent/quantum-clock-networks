# Undoing energy filters has a sharp logarithmic cost

[Study 26](README.md) · [One comparison](Square.md) · [Finite ratios](Ratio.md) · [Rare outcomes](Rare.md)

The two [oppositely scaled clocks](Square.md) supply $U(s)=e^{isP}$ and $V(t)=e^{-itQ}$, with $P,Q$ positive. Write $A=e^{-P}$ and $B=e^{-Q}$. Suppose the ordered survival probabilities satisfy
$$
\|BAx\|^2\le\|ABx\|^2+\delta\|x\|^2\qquad\text{for every }x. \tag{1}
$$
How well can we exchange the actual translations?

## Answer

Put $L\ge1$ and $0\le\delta\le e^{-16 L}$. For a unit vector $x$ write $p=\langle P\rangle_x$, $q=\langle Q\rangle_x$ for the two initial means (quadratic forms). With $a=|s|$, $b=|t|$,
$$
\boxed{\displaystyle
\|[U(s),V(t)]x\|\le
\frac{2(2+a)\sqrt{1+p}+2(2+b)\sqrt{1+q}+19(3ab+2a+2b)}{\sqrt L}.}
\tag{2}
$$
This upper bound works for arbitrary positive self-adjoint generators. The constants are conservative. **The rate is sharp even for two standard modular inclusions in a common vacuum.** At $s=t=1$, over all such pairs and unit inputs of mean $p+q\le1$, the worst error at small positive tolerance is of order
$$
(\log(1/\delta))^{-1/2}.
$$
Removing the energy restriction gives a supremum of two at every positive tolerance. At exact zero the answer is zero. A reversed (1) works equally well.

In particular finite *relative* bounds on all inputs and small *absolute* bounds on all inputs have different implications. See [Ratio](Ratio.md). The constant $\delta$ here is uniform over all preparations. A finite experiment needs a separate justification for such a bound.

## Upper bound

Let $\eta=\|[A,B]\|$. From [the one-sided estimate](Square.md), for every $u>0$,
$$
\eta\le 2\log(1+u)/u+\delta u/2.
$$
Set $r=e^{2L}$ and approximate the unitaries by continuous functions of the heat kernels, using
$$
F=(r^{-1}+A)^{-is},\quad G=(r^{-1}+B)^{it},\qquad
D=(1+rA)^{-1},\quad J=(1+rB)^{-1}.
$$
These letters are local to this proof. On a spectral value $\lambda$ of $P$, the phase difference is bounded in chord length by both $2$ and $a e^\lambda/r$. Thus
$$
\|(U-F)y\|\le(2+a)\|Dy\|,\qquad
\|Dx\|^2\le e^{-2L}+p/L.
$$
For the second assertion split the spectrum at $L$. The same statements hold on the other side.

For an arbitrary bounded $Y$ we have
$$
\|[F,Y]\|\le ar\|[A,Y]\|,\qquad
\|[D,Y]\|\le r\|[A,Y]\|.
$$
Indeed differentiate $F_\theta Y F_\theta^*$ for $0\le\theta\le1$, where $F_\theta=(r^{-1}+\theta A)^{-is}$. Inside the conjugation the derivative is
$-is(1+\theta rA)^{-1}[rA,Y](1+\theta rA)^{-1}$.
These norm derivatives follow from uniform scalar differentiation on $[0,1]$ in the spectral variable. The second estimate follows by multiplying out the two inverses.

One cannot assume the energy of $Vx$ with respect to $P$ stays small. Instead compare $UVx$ with $FGx$ by changing the inner unitary first, and use $\|DGx\|\le\|Dx\|+\|[D,G]\|$. Compare the other ordering in reverse. Applying the commutator estimates twice gives the useful finite version
$$
\|[U,V]x\|\le
2(2+a)\|Dx\|+2(2+b)\|Jx\|+(3ab+2a+2b)r^2\eta .
$$
Taking $u=e^{8L}$ gives $r^2\eta\le19/\sqrt L$. Use $Le^{-2L}\le1$ to obtain (2).

## A common modular laboratory

Here is a family for testing sharpness and failed hypotheses. Start with two independent copies of the chiral current of [CausalLine](CausalLine.md). Use their right half-line algebra $M$ and vacuum $\Omega$. On a pair of one-particle spaces $L^2(\mathbb R_+,d\lambda/\lambda)\otimes\mathbb C^2$, take any **real symmetric strictly positive** matrices $C,D_0$. Define the two one-particle groups by
$$
U_1(s)=e^{is\lambda C},\qquad V_1(t)=e^{-itD_0/\lambda}.
\tag{3}
$$
Use their bosonic second quantizations on Fock space, including the identity on the vacuum. Each group generates a standard inclusion separately. Their matrices need not be diagonalizable in a common basis.

Here are details of that last assertion.

* In the log variable $\theta=\log\lambda$ one may use the standard pair in [Longo and Witten, §2, equation (4) and the following boundary condition](https://arxiv.org/pdf/1004.0616#page=5). The real one-particle half-line subspace is specified by an analytic strip with $f(\theta+i\pi)=\overline{f(\theta)}$ and the $L^2$ strip bounds. Dilations shift the argument by a real number. The antiunitary $f(\theta)\mapsto\overline{f(-\theta)}$ preserves this real subspace by reflection of the strip, reverses the modular shifts and takes a positive translation into the inverse-momentum group of opposite sign. Its Fock lift therefore takes $M$ onto $M$ and fixes the vacuum. For second quantization see also [§3, Theorem 3.6](https://arxiv.org/pdf/1004.0616#page=12).
* A real orthogonal change of species preserves the same subspace and its Weyl algebra. Diagonalize $C$ for the first test and $D_0$ independently for the second. Every diagonal component is an ordinary half-line translation by a positive distance, or its reflected version. Its inclusion is proper, and the relative commutant contains the interval algebra with cyclic vacuum. Taking products preserves these properties. Thus the two [discrete recognition tests](CausalLine.md) are available. The modularly reconstructed generators agree with (3) by covariance of the modular operators of the translated algebras.
* Countably many such pairs may be used simultaneously. Take the one-particle direct sum and its vacuum Fock space, equivalently the tensor product with vacuum reference vectors. Finite products of local cyclic vectors are dense, for the algebras and for the interval subalgebras of the relative commutants. The commutant on the opposite half-line gives separation. A central element has scalar vacuum compression to every finite subproduct, by the factor property there. Matrix elements on finite excitations then make it scalar. Strong continuity follows first on the finite products and then by density. No finite total number of species or phase-space compactness condition is being asserted.

## Saturating the rate

Let $E_1$ project onto $(1,0)$ and $E_2$ onto $(1,1)/\sqrt 2$. Set
$$
C=4L I+\pi E_1,\qquad D_0=4L I+\pi E_2.
$$
Both ordered products of heat kernels have norm at most $e^{-4L(\lambda+1/\lambda)}\le e^{-8L}$ on a fiber. On the $n$-particle sector use the $n$th tensor power restricted to symmetric tensors. The two contractions agree on the vacuum. Thus **both orders** satisfy (1) for $\delta=e^{-16L}$ on every state, even with a vacuum component.

In real steps at $s=t=1$ the common phases cancel from the norm. The commutator on **every** fiber vector is a multiple of an isometry with scale
$$
\tfrac12|e^{i\pi\lambda}-1|\,|e^{-i\pi/\lambda}-1|.
$$
This is at least one throughout $[2/3,3/2]$ and reaches two at $1$. Take any unit one-particle packet $\psi$ in that band and
$x=\sqrt{1-w}\,\Omega+\sqrt w\,\psi$ with $w=1/(24L)$. The initial mean is at most $w(4L+\pi)3\le1$. The discrepancy is at least $1/\sqrt{24L}$. Narrowing a pure packet around $1$ instead proves the unrestricted statement.

## Verification

[LogPath](formal/LogPath.lean), [LogControl](formal/LogControl.lean), [CutoffPhase](formal/CutoffPhase.lean), [TwoClips](formal/TwoClips.lean), [EnergyBudget](formal/EnergyBudget.lean) and [RealSteps](formal/RealSteps.lean) give the estimate, including the scalar spectral inequalities. The operator calculus interface takes the inverse and derivative identities, spectral norm transfers and the two separate input tails. [HeavyModes](formal/HeavyModes.lean) and [HeavyPrice](formal/HeavyPrice.lean) check the two-component formulas, attenuation, cost and lower estimate. Passage to spectral integrals, the Fock lift and the identifications by modular theory are written. [Numerical checks](checks/square.py) exercise the finite identities and the noncommuting bands.
