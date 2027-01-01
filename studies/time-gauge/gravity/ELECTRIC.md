# A clock made from gravitational fields

In this model the geometry supplies two numbers that advance at exactly the same rate. Their difference is unchanged by every infinitesimal change of slice. On a family of nonsingular fields, asking what the second number reads when the first reads $t$ gives a quantum probability distribution. The constraints alone do not specify the experiment, a measure on solutions or which way is future.

The model has three Abelian connections and Euclidean signature. The local fields can depend on all three spatial coordinates. The transition to Lorentzian signature poses a concrete obstruction below.

## Which gravity model?

[Smolin](https://arxiv.org/abs/hep-th/9202076) motivates the Abelian model as a weak coupling limit. [Thiemann, equations 3.53 and 7.1–7.7](https://arxiv.org/pdf/2207.08302#page=12) supplies electric vector fields and derives conserved quadratic functionals using an inverse curl and a symmetric **trace-free** matrix. The trace is useful here precisely because it changes. We keep the full pairing, make the topology explicit and ask when its diagonal can be used as a clock. See also the [reduced quantization](https://arxiv.org/abs/2010.16351) and the distinct [holonomy-based approach to time](https://arxiv.org/abs/2411.19435). The construction here uses infinitesimal derivatives on polynomial tests. The representation and continuity properties of an exponentiated polymer quantization do not transfer automatically.

Take smooth periodic divergence-free vector densities $E=(E_1,E_2,E_3)$ on a three-torus with periods $2\pi$. Solving the Abelian Gauss law first allows us to treat the electric fields as configurations. Write $\langle\cdot\rangle$ for the normalized spatial integral. Use a density-two normal constraint, a lapse $f$ of weight $-1$, and units with $\hbar=1$. With the factor in the cyclic sum absorbed into the normal generator, the two velocities are

$$
L_X E_i=[X,E_i]+(\operatorname{div}X)E_i,\qquad
F_f(E)_i=-\operatorname{curl}(f E_j\times E_k)
$$

for cyclic $(i,j,k)$. The determinant $\Delta(E)$ has weight two. Define $r_f=\langle f\Delta(E)\rangle$ and use

$$
D_X=-i\,\partial_{L_X E},\qquad H_f=-i\,\partial_{F_f(E)}+k r_f .
$$

The real coefficient $k$ absorbs the coupling and normalization of a signed cosmological term. On positively oriented nondegenerate triads, $r_f$ is the rate of four-volume in the chosen cell normalization. If the usual lapse is $n=f\sqrt{\Delta}$, this equals $\langle n\sqrt{\Delta}\rangle$. The extensions through zero and to negative orientation use the **signed** determinant. They are algebraic choices.

## Local tests before imposing the constraints

[PolynomialTests](PolynomialTests.lean) identifies expressions that agree as complex functions of the fields. Tests can use arbitrary real linear and bilinear operations. The derivative is the ordinary derivative at zero of $p(E+sV)$. [ElectricFields](ElectricFields.lean), [ElectricAlgebra](ElectricAlgebra.lean), [VolumeDensity](VolumeDensity.lean) and [Cosmological](Cosmological.lean) prove

$$
[D_X,D_Y]=iD_{[X,Y]},\qquad
[D_X,H_f]=iH_{Xf-f\operatorname{div}X},\qquad
[H_f,H_g]=iD_{Q(g\,df-f\,dg)},\quad Q^{ab}=\sum_i E_i^a E_i^b .
$$

The right side acts with the current field coefficient multiplying the derivative. Both operators on the left act on all the coefficients of the inner operator. The equations hold for any polynomial test and any local descriptors in the model. [MetricResponse](MetricResponse.lean) extracts each column of $Q$ with a sine and cosine lapse and tests two distinct issues. The normal commutator is nonzero on a specified linear wave functional. A component of $Q$ itself fails to commute with a normal generator. Neither property follows by just checking the equations on solutions.

## When is there a volume clock?

Compute the matrix $B^a_i=\langle E_i^a\rangle$. [PeriodicSpace](PeriodicSpace.lean) implements smooth periodic functions, derivatives and integration. [TorusExact](TorusExact.lean) constructs an explicit periodic potential for the zero-mean part of every divergence-free field. [PeriodCriterion](PeriodCriterion.lean) proves that all normal and spatial tangent lines keep $B$ fixed.

A volume clock $T$ is a real function of the fields that has $\partial_{F_f}T=r_f$ and $\partial_{L_X E}T=0$ for every $f,X$. It can fail to move for a lapse with zero integrated rate. The result for a **whole** sector is

$$
\text{a volume clock exists at fixed } B \quad\Longleftrightarrow\quad \det B=0.
$$

The same criterion holds on the entire part of that sector with pointwise nonzero determinant. The proof distinguishes the matrix of means from the metric at a point.

* **Necessity.** At the constant field $E=B$, $F_1=0$ and $r_1=\det B$. A derivative along a stationary line must vanish. If $B$ is invertible this test field is itself regular.
* **Sufficiency.** Choose a unit vector $u$ in the kernel of $B$. Then $E_u=\sum_i u_iE_i=-\operatorname{curl} A_u$ for a periodic potential. Set $T_u=\langle A_u\cdot E_u\rangle/2$. More generally, when both $E_u,E_v$ are exact, $T_{uv}=\langle A_u\cdot E_v\rangle/2$ is independent of the potential. Integrating by parts gives $\partial_{F_f}T_{uv}=(u\cdot v)r_f$ and zero shift derivative. The formal extension of a right inverse of curl outside its range has no physical role.

See [FluxPairing](FluxPairing.lean), [HelicityTime](HelicityTime.lean) and [FluxSectors](FluxSectors.lean). This is an obstruction to one specified calibration throughout a sector. It permits other readings, clocks involving the connection and clocks on smaller patches.

## The same obstruction in the quantum equations

[PhaseSolutions](PhaseSolutions.lean) imposes actual directional derivatives on complex functions. On polynomial tests these equations are precisely the joint kernel above. For any calibrated clock, multiplication by $\exp(-ikT)$ takes solutions at coefficient $j$ bijectively to solutions at $j+k$. It preserves the pointwise modulus.

At $k\ne0$ an everywhere unit-modulus solution on the regular sector exists **if and only if** $\det B=0$. On the singular-matrix side the phase itself works. On the full-rank side, $H_1p(B)=k\det(B)p(B)$ forces a node. This proof does not exclude states with nodes or distributions.

## From an exact orbit to a quantum question

Put $A=(\cos z,\sin z,0)$, $B'=(-\sin z,\cos z,0)$ and $Z=(0,0,1)$. In [TurningFrame](TurningFrame.lean) and [ClockOrbit](ClockOrbit.lean) the frame $(aA,bB',Z)$ has period matrix $\operatorname{diag}(0,0,1)$, determinant $ab$ and unit-lapse velocity $(bA,aB',0)$. Choose $a=\sqrt{2t}$, $b=\sqrt{2(t+d)}$ on $t>\max(0,-d)$. The positive lapse $1/(ab)$ generates exactly this curve in the full equations. Its volume rate is one. The two diagonal clocks for the first and second internal directions read $t$ and $t+d$. In particular $d$ ranges over the whole real line on *regular* triads.

[RelativeStates](RelativeStates.lean) constructs joint solutions on the **entire** rank-one sector, including arbitrary inhomogeneous deformations,

$$
p(E)=e^{-ikT_1(E)}\,u(T_2(E)-T_1(E)).
$$

Every differentiable $u:\mathbb R\to\mathbb C$ works. Conversely, suppose a joint solution has an ordinary two-variable derivative on positive $(a,b)$ in the displayed family. [OrbitReduction](OrbitReduction.lean) proves that its restriction is $e^{-ikt}u(d)$ for a unique differentiable $u$. The chain rule requires this extra regularity. Merely possessing directional derivatives in the constraint directions would leave a gap. The result classifies the restrictions. Other information about the field may be lost.

Choose $d\in[0,1]$ for a common interval accessible at every $t>0$. [PhysicalReading](PhysicalReading.lean) maps the original regular solutions linearly and densely into $L^2([0,1],dd)$. The quotient identifies exactly the solutions agreeing on this part of the family. With the first clock set to $t$, the second-clock event $T_2\le c$ acts as the orthogonal projection onto $d\le c-t$. On the normalized constant profile,

$$
F_t(c)=\max(0,\min(c-t,1)),\qquad
\sup_c|F_s(c)-F_t(c)|=\min(|s-t|,1).
$$

This is a comparison of settings in one state. No change of state along an arbitrary choice of slicing is being observed. A classical random offset also gives these threshold probabilities. A different, coherent projection distinguishes two joint states having identical threshold statistics with probabilities one and zero. See the [profile proofs and calibration assumptions](Profiles-notes.md). The field equations do not establish access to that measurement, force this particular quotient, or prove that the clocks form a complete gauge fixing.

## Two failures that matter

* [ShiftSymmetry](ShiftSymmetry.lean) allows any linear realization of the polynomial waves in a positive complex inner product space. If every spatial generator is symmetric there, every smeared determinant must become zero. A single sine shift exchanges the constant and cosine smearings up to a factor $-i$. Their sum and difference have imaginary eigenvalues. Symmetry makes both null. Further shifts then generate every smearing. Thus a faithful symmetric realization on this whole domain is impossible. The quotient on solutions above uses a different domain and serves a different purpose.
* [The signature test](Signature-notes.md) excludes a Lorentzian bracket with positive spatial metric for **any** constant real internal mixing of these normal velocities, even with polynomial multiplication terms. This motivates going back to metric variables and their second-order kinetic operator.
