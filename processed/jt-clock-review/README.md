# Does the geometry select the proposed clock?

Review of *Page-Wootters time from gravity’s own clock: a two-dimensional model* · 24 December 2026 · Working calculation, unreviewed

**I would pursue the gravitational momentum identity.** There is a short independent classical check in the zero-regulator limit. It gives the proposed answer in an appropriate corner frame and predicts a correction if the matter labels in the source paper are retained. The conditional matter evolution then has a natural parameter. This is progress from the [four-symbol model](../black-hole-time/README.md), where only a layout was recovered. Neither calculation identifies a measurement that starts the evolution.

I read the submitted HTML. The archive transfer failed, so I could not inspect or rebuild its Lean project. [Corner.lean](Corner.lean) is an independent check of the calculus below using the repository's existing Lean version. It does not certify the archive or the gravitational assumptions.

## 1. The matter-dependent momentum

Use [Chandrasekaran, §2, equations (2.2)–(2.10)](https://arxiv.org/pdf/2611.34924#page=7). Equation (2.9d) checks how the momentum varies under a particular homogeneous change of the dilaton at fixed matter and corner charges. It would also hold with a function of matter, clock reading and fixed corner charges added to that momentum. The decisive calculation is to pull back (2.6) itself.

Here is my check. Assume smooth classical profiles and variations, remove the small tip regulator, use a common smooth frame there and take the symplectic potential in (2.6) with the corner convention of (2.7). Assume no further finite contribution from the shrinking initial slice. The regulator at the tip and the upper bound on permitted readings are two separate restrictions. Write $L$ for the curvature radius and $\eta=\pm1$ for the right and left rays. Put

$$
x=|\sigma|,\qquad z=\tan x=u/L,\qquad b=\tan\sigma_S=u_*/L,\qquad
q=z/b,\qquad s=\log b .
$$

The dimensionless logarithm differs from the proposed parameter by a constant for any fixed choice of units. In the coordinates of (2.3), $\tau=x-\sigma_S$. Along either ray the coframe and connection in this gauge are
$$
e^0=L\,\frac{dz}{\sqrt{1+z^2}},\qquad e^1=\eta e^0,\qquad
\omega^{01}=\eta\,\frac{z\,dz}{1+z^2}.
$$

Vary $s$ holding the fractional coordinate $q$ fixed. Both $z$ and $dz$ scale together. Hence
$$
\partial_s e^0=\frac{e^0}{1+z^2},\qquad
\partial_s e^1=\eta\partial_s e^0,\qquad
\partial_s\omega^{01}=\eta\frac{2z\,dz}{(1+z^2)^2}.
$$

Equation (2.9a) gives $(Y_0+\eta Y_1)e^0=-\eta\,d\Phi$. The opposite integration orientation on the left cancels the left-ray sign. On each ray the coefficient of $\delta s$ in the gravitational potential, before adding a frame variation, reduces to

$$
\begin{aligned}
\int_0^b\left[-\frac{\Phi'}{1+z^2}+
                  \frac{2z\Phi}{(1+z^2)^2}\right]dz
&=\left[-\frac{\Phi(z)}{1+z^2}\right]_0^b\\
&= -\Delta\Phi+\Phi_S\,\frac{b^2}{1+b^2}.
\end{aligned}
$$

Here $\Delta\Phi=\Phi_S-\Phi(0)$ on that ray. There was **no vacuum restriction on the profile**. At fixed matter profile in $q$, the scalar variation term has zero coefficient along this variation. More generally the scalar one-form in (2.7) uses $\int\partial_q\phi\,\delta\phi|_q\,dq$ in these variables. Thus its independent profile variations remain present.

The remaining corner term is
$$
\Phi_S\frac{b^2}{1+b^2}\,\delta s
   =\Phi_S\,\delta\left[\tfrac12\log(1+b^2)\right].
$$
For fixed $\Phi_S$ this is exact. For variable charges it combines with $\Phi_S\delta\Gamma_S$ by the explicit change $\widetilde\Gamma_S=\Gamma_S+\tfrac12\log(1+b^2)$. Dropping it at variable charge without that change would change the symplectic form. In this frame, summing the two contributions gives
$$
\boxed{p_s=u_*p_{u_*}=-\sum_{\rm rays}\Delta\Phi.}
$$
This conclusion uses the specified moving pullback, matter coordinates and corner convention. A derivation allowing general boundary prescriptions, nontrivial tip degrees of freedom and quantum field domains remains to be done. Matching (2.9d) is a consistency check. At fixed corners its homogeneous variation gives $-2c\sin\sigma_S\,\delta s=-2c\sec\sigma_S\,\delta\sigma_S$, as required.

## 2. Which matter profile is fixed?

The source paper's coordinate is $v=2\lambda/w$, whereas the submitted derivation needs $q=u/u_*$. Equation (2.4) at zero regulator gives
$$
z=\sinh(v\,\operatorname{arsinh} b),\qquad
\chi(z)=\left.\partial_s z\right|_v
=\sqrt{1+z^2}\,\frac{b}{\sqrt{1+b^2}}\,
\frac{\operatorname{arsinh}z}{\operatorname{arsinh}b}.
$$
Write $h(z)=\chi(z)-z$. It vanishes at both ends. At fixed $v$ profile, changing $s$ gives $\partial_s\phi|_q=-h\partial_z\phi$. Substitution into the scalar one-form predicts, in the same corner frame,
$$
p_s^{(v)}-p_s^{(q)}
=-\sum_{\rm rays}\int_0^b h(z)\,T_{zz}(z)\,dz,
\qquad T_{zz}=(\partial_z\phi)^2 .
$$
An independent check comes from changing the displacement field in the gravitational term by $h$. The connection terms combine with the coframe variation into an endpoint term $[\Phi z h/(1+z^2)]_0^b=0$. The remaining integral is $-\int\Phi'h'=\int\Phi''h=-\int T_{zz}h$ by (2.5). These are two ways to calculate the **same** correction. Adding them would count it twice.

For a concrete distinction set $b=\sinh(2t)$ and put a narrow positive pulse near $v=1/2$, so $z=\sinh t$. Then $\chi/z=1/(1+\tanh^2t)<1$ for $t>0$. The correction is positive for a sufficiently localized pulse. The submitted note acknowledges the label difference. Writing out the correction makes it possible to test the identification away from small diamonds.

A classical coordinate change on the profiles still requires an implementation on the chosen quantum field space, including endpoint conditions. The natural question is whether a physically fixed detector has the same predicted correlations after both states and observables are transformed.

## 3. What is the evidence for measurement creating time?

Adopt the proposed quantum change of description $U_s=\exp(isK/\hbar)$ with a fixed self-adjoint $K$. In a gain sector with value $g$, the fractional wavefunction is proportional to $e^{-igs/\hbar}\psi$. Multiplying by $U_s$ and differentiating on the domain of $K$ gives
$$
i\hbar\partial_s\Psi_{\rm affine}=(g-K)\Psi_{\rm affine}.
$$
The sign is consistent. One must interpret the constant-norm sharp sector as a generalized eigenstate or a state in a physical fiber. It is not a normalized wavepacket over the entire real line. Decomposing a Hilbert space into sectors does not itself prohibit coherent superpositions of them.

**Control for the cap.** Work even on $s<s_{\max}$. Let $f$ be any normalized clock envelope supported below that bound and take a product $f(s)\psi$ in the fractional representation. In the affine representation,
$$
\Psi(s)=f(s)U_s\psi,\qquad
\rho_{\rm matter|s}=U_s|\psi\rangle\langle\psi|U_s^\dagger
\quad(f(s)\ne0).
$$
The scalar amplitude cancels on conditioning. This is the note's weaker uncorrelated case applied to a restricted range. The conditional density matrices follow the exact unitary orbit on their support, even though there is no unitary group translating every clock reading by every real amount within that range. This example does not satisfy a global sharp-gain constraint. It separates a statement about observable conditional states from a stronger statement about an exact symmetry of the universe.

**Control for a moving observable.** For a fixed fractional detector effect $E$, the corresponding affine effect is $E_s=U_s E U_s^\dagger$. Its probability is constant,
$$
\operatorname{tr}(U_s\rho U_s^\dagger E_s)=\operatorname{tr}(\rho E).
$$
A detector fixed in affine distance instead tests a potentially changing probability. Both can be legitimate questions. To argue that evolution is observable, specify which physical relation holds the apparatus fixed, what algebra the observer can access, and how a record is encoded. A propagator alone does not model the apparatus. Neither the change of variables nor conditioning requires a physical collapse. Neither derives the presence or absence of time when no reading is recorded.

## 4. The thermal claim needs a specified region

For the usual conformal vacuum on a fixed finite null interval $(0,U)$, the modular generator, the flow selected by that state and set of observables, has stress weight proportional to $u(1-u/U)$. It fixes both endpoints. The weight $u$ dilates about the tip and moves $U$. A full half-ray can have the dilation flow. Allowing arbitrarily large finite diamonds does not automatically give each one the half-ray algebra. Compare [Cardy and Tonni, equations (3)–(4)](https://arxiv.org/pdf/1608.01283#page=3), [Casini, Testé and Torroba, equation (3.26)](https://arxiv.org/pdf/1703.10656#page=16) and [Fröb, §§2.2–2.3](https://arxiv.org/pdf/2308.14797). A different gravitational observable algebra or a concrete conformal map may justify another identification. That derivation is missing.

There is a simple competing gravitational expression. From $\Phi''=-T$, integrating twice gives
$$
\int_0^U u(1-u/U)T(u)\,du
=\frac{2}{U}\int_0^U\Phi(u)\,du-\Phi(0)-\Phi(U).
$$
A pulse centered halfway along the ray gets half the proposed boost weight. This mismatch depends on position, so a universal change of units cannot fix it. The coordinate $\log[u/(U-u)]$ translates under the finite-interval flow. Here $u$ is an interior position and $U$ is held fixed. This is a candidate comparison, not an identification with the moving corner clock.

## 5. Assessment and verification

The connection between a gravitational degree of freedom and a Page–Wootters reduction already has close precedents, including [Freidel and Kirklin, §7](https://arxiv.org/pdf/2604.02228#page=47) and [Blommaert and Chen](https://arxiv.org/abs/2602.22153) for a different two-dimensional gravitational clock. The specific matter-dependent momentum and its quantum implementation are where I would focus a novelty check. Priority remains unverified.

The next decisive test is to construct the **same physically anchored detector** in both descriptions, including the field representation and boundary conditions. Compare its statistics for a coherent state and for dephasing in the geometric reading. If all accessible statistics agree, those data cannot establish a physical onset caused by measurement. If they differ, identify the interference test and whether the observer can still keep the reading. No ready memory should be supplied in either case.

The [independent Lean file](Corner.lean) checks the total derivative, its integral, the logarithmic frame derivative, and the integration-by-parts identity for relabeling. It assumes the indicated derivatives and integrability. It does not derive the action, boundary prescriptions, quantum equivalence, or modular flow. The [run log](verification.txt) records Lean 4.24.0 and the four axiom reports. To reproduce with that toolchain on the path and the repository's Mathlib cache, run from the repository root.

~~~sh
export LEAN_PATH=$(printf '%s:' "$PWD"/papers/cycle-obstruction/formal/.lake/packages/*/.lake/build/lib/lean)
lean --trust=0 -DwarningAsError=true pending/jt-clock-review/Corner.lean
~~~

