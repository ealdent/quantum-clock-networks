# The cost of a stationary clock report

In the [history test](README.md) the order of fit is determined by $z-x$, the difference of two clock correlations. Here a physical reader generates that difference under a fixed, unbiased clock calibration. For a given report accuracy there is an exact **minimum** difference. A single spin with a conserved display attains it. This is an equilibrium statement, with no assumption of preparation, waiting for equilibration or measurement at a particular time.

## 1. Why call this a clock?

The bare two-spin energy in dimensionless units is $H_0=-a(K_x+K_z)$, $a>0$, with $K_x=X_C X_B$ and $K_z=Z_C Z_B$. The sign $Z_C$ anticommutes with $K_x$ and commutes with $K_z$. It connects energy sectors separated by the one fixed gap $2a$ and has no diagonal part within an energy eigenspace. In particular

$$
[H_0,[H_0,Z_C]]=4a^2 Z_C .
$$

The same holds for $X_C$ with the two roles exchanged. Each sign and its normalized first commutator span a two-dimensional rotation under conjugation by the bare energy algebra. Either can therefore serve as the phase readout of a two-level periodic clock. A chosen energy, complementary bases and the existence of a mathematical rotation group are physical inputs. No parameter of that group is used to order the questions. This is a limited periodic clock, with no count of cycles or supplied duration. Coupling to a reader can spoil the ideal single-gap property.

## 2. Reader class and statement

Put the inverse temperature into the dimensionless Hermitian operator $H$. Give the clock an arbitrary finite reader $L$ and allow

$$
H=-a(K_x+K_z)+I\otimes V_0 + Z_C\otimes V_1,\qquad
\rho=e^{-H}/\operatorname{tr}(e^{-H}).
\tag{7}
$$

The $V_i$ act only on $L$, and need not commute. This includes every reader interaction that touches only $C$ through its $Z$ sign. A direct bias of that sign is included in the model. To speak of informative measurement, require $\langle Z_C\rangle=0$, so a constant guess cannot help. Equation (7) specifies one joint state, with no ready pointer. It has full rank at finite coefficients.

For any reader sign $M$ put $d=|\langle Z_C M\rangle|$. With balanced clock outcomes the binary guessing accuracy is $(1+d)/2$ after the better relabeling. The best $d$ is the trace norm of $\operatorname{tr}_{CB}(Z_C\rho)$, by diagonalizing this Hermitian matrix. No restriction to a particular reader basis is needed. Conserved displays are a subset of these tests.

Let $b\ge0$ solve

$$
d=\frac b{\sqrt{a^2+b^2}}\tanh\sqrt{a^2+b^2}.
$$

It exists uniquely for $0\le d<1$, since both factors increase with $b$ and the product ranges from zero to one in the limit. Write $r_b=\sqrt{a^2+b^2}$.

**Theorem.** For $x=\langle K_x\rangle$, $z=\langle K_z\rangle$,

$$
\boxed{z=\tanh a,\qquad 0<x\le \frac a{r_b}\tanh r_b.}
\tag{8}
$$

Consequently a positive report bias forces a strict orientation. In the path example the minimum adjacent score gap at cell quality $\lambda$ is exactly

$$
\frac{\lambda(2+\lambda)}{8}
\left(\tanh a-\frac a{r_b}\tanh r_b\right).
$$

An arbitrarily large or internally coherent reader cannot reduce this price at fixed report quality. The bound is a minimum over the calibrated family, not a claim about a clock with arbitrary extra fields or an arbitrary stationary ensemble.

### Proof

The two $K_z$ blocks are identical apart from the energy offset, since $X_B$ exchanges them and preserves all other terms. Hence $z=\tanh a$. Write $U=K_x$ and $V=Z_C M$, choosing the sign of $M$ to make its correlation $d\ge0$. These are anticommuting Hermitian involutions. In a suitable tensor decomposition they are Pauli $X,Z$ on one factor. To see it, choose a basis in $V=+1$ and its image by $U$ in $V=-1$. Trace out the other factor and average a two-by-two density matrix with its transpose to leave only $X,Z$. Equivalently average the relative-entropy comparison over complex conjugation using joint convexity. This gives a real qubit with components $(x,d)$.

Use the comparison state $\rho'=Z_C\rho Z_C$. This changes only the sign of the $-aK_x$ term in (7). The relative entropy, using natural logs, is

$$
D(\rho\Vert\rho')=\operatorname{tr}\rho(\log\rho-\log\rho')=2ax .
$$

It is strictly positive since $a>0$ and the two full-rank density matrices differ. In the reduced qubit $x$ changes sign and $d$ does not. Relative entropy cannot increase under restriction to the factor or the real averaging just described. For background see [Müller-Hermes and Reeb on monotonicity under positive trace-preserving maps](https://arxiv.org/abs/1512.06117). The real averaging is positive and trace preserving. With $r=\sqrt{x^2+d^2}<1$, the two qubit logarithms are scalar plus $\operatorname{artanh}(r)(\pm x X+d Z)/r$. Therefore

$$
2ax\ \ge\ 2x^2\operatorname{artanh}(r)/r .
$$

The function $x\operatorname{artanh}(\sqrt{x^2+d^2})/\sqrt{x^2+d^2}$ is strictly increasing for $x\ge0$ inside the disk, by the positive series for $\operatorname{artanh}(r)/r$. Substitution of $x_0=a\tanh(r_b)/r_b$ gives $a$. This proves (8). In particular $x_0<\tanh a$ for $d>0$.

There is a converse **inside this family** if $d$ is optimized. If every report has zero bias, the expectation of $Z_C V_1$ vanishes. Conjugating by $K_x$ reverses just that coupling, so the relative entropy to the conjugate is $-2\langle Z_C V_1\rangle=0$. Equality of full-rank states forces $V_1=0$. Thus any nonzero coupling in (7) produces both a nonzero optimized bias and a strict preference. Outside the balanced case, part or all of that bias could be a constant prediction. It is important to test balance.

### Equality, full support and stability

Use one spin and $V_0=0$, $V_1=-b Z_L$. The sign $Z_L$ commutes with the whole law. The density is

$$
\rho=\frac18(I+\tanh(a)K_z)
\left[I+\frac{\tanh r_b}{r_b}(aK_x+bZ_C Z_L)\right].
$$

The first sign commutes with the bracket, and the two terms inside the bracket anticommute and square to the identity before scaling. Direct traces give equality in (8) with $M=Z_L$. Every single spin is maximally mixed and the joint state is full rank. The record sign can be rechecked without changing the equilibrium state. This is an exactly stable correlation. Since the sign is conserved, there is no derivation of a process writing it from an earlier uncorrelated value.

For $a=\log 2$, $b=\sqrt3\log 2$ and $u=v=4/5$,

| Quantity | Value |
|---|---:|
| Clock correlations $z,x$ | $3/5,\ 15/34$ |
| Reader accuracy | $(1+15\sqrt3/34)/2\approx88.21\%$ |
| Adjacent score difference | $1782/53125\approx0.03354$ |

Each pair gap remains the same for any length of the path. A display with opposite outcome has the same effect on the score. It is the choice of *which observable is coupled* that distinguishes the two senses of the path. Exchanging $X,Z$ on the clock and using the opposite contact reverses the preference. One can put both designs in a single law using a fair internal setting sign as a block label. The blocks have identical partition sums. Reading the label separates opposite orders. Averaging over it gives $x=z$. This construction does not explain a particular value of the setting.

## 3. Counterfeit and limits of inference

Remove the reader and replace the bare energy by

$$
H_{\rm fake}=-\operatorname{artanh}(x)K_x-aK_z .
$$

For the saturating example this gives exactly the same reduced clock density matrix and therefore **all** clock and cell evidence, not merely the same winning order. For a general reader (7), the joint $K_x,K_z$ statistics still factor because $X_B$ identifies the two $K_z$ blocks. The same counterfeit reproduces all scores even if other clock statistics differ. It changes the bare calibration. A verified symmetric bare law is doing important work.

There are other ways to obtain the signal with no accessible record. Apply the random sign operation $(1-p)\rho_0+p Z_C\rho_0 Z_C$ to the bare clock ensemble. This gives $x=(1-2p)\tanh a$ with unchanged $z$. Choosing $p=(1-x/\tanh a)/2$ matches the same example. This is an alternative state assignment in a stationary model, since the result still commutes with the bare energy. No claim that an actual random operation occurred is required.

A converse failure is possible if the calibration permits two independent readers, one coupled through each axis with equal strengths. The law with terms $-b(Z_C Z_L+X_C Z_{L'})$ has a symmetry exchanging the two axes and readers, so $x=z$. Both pointer signs are conserved. Both correlations are positive for $b>0$. Indeed the log partition sum is even in $b$ by flipping both pointers, and strictly convex because the summed coupling is nonscalar and the state is full rank. Its derivative is the sum of the two correlations, which symmetry makes equal. This realizes two informative reports and no selected direction.

**Therefore obtaining information and selecting an ordering are logically distinct outside the calibrated, one-axis equilibrium family.** The test neither establishes the occurrence of collapse nor requires one. The stationary expression cannot tell how the joint state came about.

[Preference.lean](Preference.lean) checks the scalar inversion, radius and score arithmetic. [check.py](check.py) checks the eight-dimensional matrix identities at the example coefficients. The entropy reduction, sharpness, converse and competing-reader arguments above are written proofs.
