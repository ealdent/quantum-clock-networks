# Recovering hidden energy levels from static moments

A stationary source and one binary question can have the simplest possible oscillating two-point signal, a single cosine, while a succession of questions visits a long chain of positive and negative energies. **When does the collection of static distributions force the whole chain?**

The result here recovers a family of such clocks, layer by layer, against **arbitrary stationary competitors** with a simple occupied line. The competing clock need have no proposed chain, no given dimension, no upper bound on energy, and no requirement to place the preparation at the bottom of the spectrum. At an intermediate step the proof allows arbitrary leftover spectral weight. A positivity test on one real weighted sum prevents that weight from simulating a change in energy sign.

In a broad subclass even the weighted sum is unnecessary. The sums of just two questions at a time suffice. There is also a counterexample showing where this simplification fails. The full recovery theorem has a sharp degree threshold. It implies a sharp delay in **classical** distinguishability of some of the clocks.

[ENDPOINTS](ENDPOINTS.md) identifies the whole clock at the sharp ordinary depth $d+2$, retaining only first–last agreement. [RETURN-CHAIN](RETURN-CHAIN.md) instead uses a final prepared-ray test and removes simplicity. [TRANSPORT](TRANSPORT.md) shows what a missed terminal sign can do after one cycle.

## 1. Statement

Use reflections $R_x=2P_x-I$ for each binary test so that a yes answer has value $+1$. In a fixed unit state $g$, supply the real moments
$$
              m_k(f)=\left\langle g,\left(\sum_x f_xR_x\right)^k g\right\rangle
$$
for finitely supported real $f$. The labels have no dates attached. This assumes access to combined observables. Equivalently use the independent randomized tests of [ERASED](ERASED.md#1-information-in-the-parity-bit), retaining the final parity bit for each choice of distribution and length. In the latter protocol the laboratory already has an order of operations. The theorem concerns the recovered label geometry and the compatible dynamics.

A stationary realization consists of $U_t=e^{-itH}$ strongly continuous, $U_tg=g$, $\ker H=\mathbb Cg$ and $R_t=U_t R U_t^*$ whose full orbit is the set of labels. As in [ORIGIN](ORIGIN.md), labels are distinguished by their first vectors $R_xg$. Frequencies are angular. We use complex inner products linear in the second slot. Take the following **reference** family.

* Choose $d\ge2$ and positive integers $1=n_1<n_2<\cdots<n_d$. A layer $j<d$ has two orthonormal levels $e_{j,+},e_{j,-}$ at $+n_j,-n_j$. In it choose $-1<\lambda_j<1$, with $\lambda_1\ne0$. Put
  $$
  a_j=\sqrt{(1+\lambda_j)/2},\quad b_j=\sqrt{(1-\lambda_j)/2},\quad
  x_j=a_j e_{j,+}+b_j e_{j,-},\quad
  y_j=i(b_j e_{j,+}-a_j e_{j,-}).
  $$
  The last layer consists of a single unit $x_d$ at energy $\lambda_d n_d$ with $\lambda_d=\pm1$. Joint sign reversal is allowed. The occupied state $g$ at zero is perpendicular to all layers.
* Write $y_0=g$. At label zero, the reflection interchanges $y_{j-1}$ and $x_j$ for $1\le j\le d$. Translate it by $U_t$. This gives a $2d$-dimensional clock with rank-$d$ yes projection. All levels are reachable from $g$ because each pair $x_{j,t}=U_t x_j$ as $t$ varies spans its layer. Repeated gaps between energy levels are allowed. The four-level clocks in [FOURTH-RECORDS](FOURTH-RECORDS.md#4-two-four-level-clocks) have $d=2$.

**Theorem.** If a stationary realization agrees on the given moments through degree $2d+2$ with a reference, it has the same reachable clock, up to unitary identification or simultaneous complex conjugation and the arbitrary conventions for time. In particular, all ordered probabilities agree. The reference can be recovered without an initial list of its frequencies, signs or length. The assertion is conditional on membership of the data in the indicated family. It does not assume that a competing device is in that family.

* Degree $2d+1$ does not suffice. Even **all real parts of ordered moments** through that degree can be the same. The two choices of the last sign give an example for every reference.
* With this last sign unknown, every experiment with at most $d+1$ successive questions has exactly the same statistics for the pair. An experiment of length $d+2$ with alternating labels distinguishes them. The first and last answers alone suffice as an output.
* With all $n_j$ odd, or all adjacent frequency increments at least two, one needs only the even moments of $R_x+R_y$ on every pair through degree $2d+2$. The same holds for **any** $d=2$ in the stated family. For general increasing frequencies a small additional class of real combinations suffices, described in section 5.
* In general two-label data cannot be substituted unconditionally. Section 7 gives eight- and ten-dimensional systems indistinguishable on every two-label combination through degree eleven. A different real combination distinguishes them at degree ten. The smaller reference has $d=4$. The larger clock uses a repeated absolute frequency.

This is an inverse result about a particular observable and preparation. The energy spectrum on a decoupled space is unconstrained. Recovering ordered predictions does not derive the performance of the measurements, identify the past versus the future, or select a thermodynamic arrow.

## 2. The first layer and the next unknown vector

The first moment is zero for each reflection. Polarize the second. The real Gram of the first vectors $R_xg$ is the full unit circle with scalar product $\cos(t-s)$. Thus the labels themselves give an angular coordinate, up to origin and reflection. Any competing continuous translation is a continuous homomorphism into the rotations of this circle and covers it. Fix the positive time unit and align orientations. Every return through $2\pi$ fixes each question, hence fixes every reachable vector generated by words from $g$. Work on their closed complex span. There are only integer frequencies on this span. One way to see this is to apply the spectral theorem to $U_{2\pi}=I$. No bound on multiplicities or on the integers is used.

For any unit vector $v$ in this span its real autocorrelation is
$$
      \operatorname{Re}\langle v,U_t v\rangle
        =\sum_{m\ge0}p_m\cos(mt),
$$
with $p_m$ the squared norm in the absolute frequency $m$. The series converges absolutely, with $p_m\ge0$, $\sum p_m=1$. In particular the first vector $x_1=Rg$ must have absolute frequency one. The unknown $+1,-1$ weight difference is $\lambda_1$. Choose the vectors along its two spectral components as in section 1 when both are present. If only one is present the vector is already terminal and $R$ interchanges it with $g$.

In these coordinates at layer $j$, set
$$
 c_j=\cos(n_jt),\quad S_j=\sin(n_jt),\quad h_j=\lambda_j S_j,
 \qquad b'_j=\sqrt{1-\lambda_j^2}\,S_j .
$$
The matrix of $U_t$ on $(x_j,y_j)$ is
$$
               \begin{pmatrix}c_j-ih_j & b'_j\\-b'_j & c_j+ih_j\end{pmatrix}.        \tag{1}
$$
Whenever a layer is interior, the next candidate is **defined** by $x_{j+1}=R y_j$. Orthogonality and $R^2=I$ place it perpendicular to the previous layers through $j-1$ and to $x_j$. It need not yet be perpendicular to $y_j$. Its whole orbit is perpendicular to the previous layers through $j-1$ since they are invariant. Its mass at zero vanishes by simplicity of the occupied line. If the next real autocorrelation is determined to be $\cos(n_{j+1}t)$ at a strictly higher frequency, the new orbit is automatically perpendicular to the whole prefix and (1) applies again. A terminal sign instead ends the reachable span.

For the first step let $T=R+R_t$. Then
$$
 T^2g=2(1+\cos t)g-b'_1(x_2-x_{2,t}).
$$
The second term vanishes at a terminal. Thus
$$
 \frac{\langle g,T^4g\rangle-4(1+\cos t)^2}{2\sin^2 t}
            =(1-\lambda_1^2)\big(1-\operatorname{Re}\langle x_2,U_t x_2\rangle\big).          \tag{2}
$$
Extend by continuity where necessary. Average over a period to get $1-\lambda_1^2$ and then recover $n_2$. Take $\lambda_1>0$ by simultaneous conjugation. This is the one-cosine version of [the hidden-line argument](HIDDEN-LINE.md). A degenerate occupied energy could confound (2) with unknown zero-frequency mass.


## 3. What one more pair moment measures

Fix any $j\ge2$ at which the earlier layers, including their signs, and the present absolute frequency $n=n_j$ have been recovered. Write $p=n_{j-1}$ and $\lambda=\lambda_j$. Denote the unknown next cosine series by $D(t)$, always multiplied by $1-\lambda^2$, with that product zero at a terminal. Put
$$
 \begin{split}
  e_i&=(-1)^{i-1},\quad r_i=e_i c_i,\quad A_i=r_i-i_{\mathbb C} h_i,\qquad
   B=\prod_{i<j}(1-\lambda_i^2)S_i^2,\\
  Q_j(t)&=-h_1+\sum_{i=1}^{j-2} e_i(c_i h_{i+1}+c_{i+1} h_i)
                          -r_j h_{j-1}.
 \end{split}                                                                      \tag{3}
$$
Here $i_{\mathbb C}$ is the imaginary unit. A formula for the part of the $(2j+2)$nd pair moment that is not already known is
$$
 \boxed{ E_j(t)=
       e_{j-1}\{\lambda^2 c_{j-1}+(1-\lambda^2)D(t)\}
        + 2\lambda\,\frac{Q_j(t)}{S_j(t)} .}                                      \tag{4}
$$
More precisely one subtracts known terms from a real alternating moment and divides by $B S_j^2$ on the dense complement of the finitely many zeros. The ratio in (4) **may have poles**. Equalities after clearing the $S_j$ denominator hold everywhere by continuity. There is no assumption that the normalized data have a finite value at every lag.

### Derivation using a return amplitude

Let $W=RR_t=R U_t R U_t^*$ and $\mu_m=\langle g,W^m g\rangle$. Since $T^2=2I+W+W^*$, the even moments on a pair recover $\operatorname{Re}\mu_m$ successively. In the expansion of $(2I+W+W^*)^m$, the top coefficient on $W^m$ is one, and so is the coefficient on $W^{-m}$. The imaginary parts are not inputs.

Here is a direct local derivation of the required Schur recursion. In the sequence of orthogonal sites
$$
                        g,\ x_2,\ y_2,\ x_4,\ y_4,\ \ldots
$$
the first factor $R U_t R$ of $W$ acts on site pairs $(0,1),(2,3),\ldots$ by (1) from the intervening odd layers. The second factor $U_t^*$ fixes site zero and acts on pairs $(1,2),(3,4),\ldots$ by the adjoints from even layers. Only the identified prefix is used. On bond $i$ from site $i-1$ to site $i$, the incoming reflection coefficient is $\rho_i=c_i-i_{\mathbb C} e_i h_i$, the reflection from the other side is $\bar\rho_i$ and the product of the two transmission coefficients is $-(b'_i)^2$.

For clarity, regard an application of each of the two factors as a half step. Starting at the left of bond $i$ when it is due to act, count an immediate reflection with degree zero and each additional two half steps with one power of a formal variable $z$. Let $F_i$ give amplitudes for returning to this left site for the first time in such a path. After transmission to the right, each return from the next bond can be followed by reflection back into that bond, until transmission out to the left. Thus
$$
 F_i=\rho_i-\frac{(b'_i)^2 z F_{i+1}}{1-\bar\rho_i z F_{i+1}}.
$$
The argument can be made just by inserting the site projection and its complement between successive half steps. At the end of the known prefix, only the constant term of the next return series is used. If $j$ is odd that term is $\langle x_{j+1},U_t^* x_{j+1}\rangle$. If $j$ is even it is $\langle y_j,R U_t R y_j\rangle$. Both have real part $D(t)$. Arbitrary couplings further on only affect later terms. A vanished transmission stops the recursion.

After $f_i=e_i F_i$ this becomes
$$
 f_i=A_i+\frac{(1-|A_i|^2)z f_{i+1}}{1+\bar A_i z f_{i+1}},
 \qquad
                \sum_{m\ge0}\mu_m z^m=\frac1{1-z f_1}.                         \tag{5}
$$
At site zero the initial factor $U_t^*$ acts trivially. The second equation sums any number of returns. These are formal power series identities to the needed order, so no analytic convergence convention is needed.

Calculate the known prefix contribution $\mu_{j+1}^{(0)}$ from (5) with $f_j$ set to zero. Expanding the next two coefficients gives
$$
 \begin{split}
 \mu_j-\mu_j^{(0)}&=B A_j,\\
 \mu_{j+1}-\mu_{j+1}^{(0)}
    &= B\left[(1-|A_j|^2)A_{j+1}
          -\bar A_{j-1} A_j^2
          +2 A_j \left(A_1-\sum_{i=1}^{j-2}\bar A_i A_{i+1}\right)\right].
 \end{split}                                                                     \tag{6}
$$
For the second line, $A_{j+1}$ means the appropriately signed next constant term. To check the expansion, the first step out of $f_j$ gives the quadratic term $-\bar A_{j-1}A_j^2$ from a single denominator. Every earlier step transports the difference with one extra factor $(1-|A_i|^2)z$ and the two inverse denominators, whose product has linear term $-2\bar A_i A_{i+1}z$. The final return sum adds $2A_1 z$. This proves (6), including $j=2$.

Take the real part of the second line. After subtracting the terms independent of $\lambda,D$ and dividing by $B S_j^2$, the first term yields $e_{j+1}(1-\lambda^2)D$, the second gives $r_{j-1}\lambda^2-2 r_j h_{j-1}\lambda/S_j$, and the last completes (3)–(4). This derivation explains why the imaginary parts of earlier return amplitudes can constrain real data later.

### A first recovery criterion

The trigonometric polynomial $Q_j$ is never identically zero in this family. Let $k<j$ be the largest index with $\lambda_k\ne0$. The sine at frequency $n_k+n_{k+1}$ has coefficient $e_k\lambda_k/2$ in (3). Every other frequency is strictly smaller after omitting zero terms. In particular the degree of $Q_j$ is at most $n+p$.

If $S_j(t_0)=0$ and $Q_j(t_0)\ne0$, then
$$
                  \lambda=\frac{\lim_{t\to t_0} S_j(t)E_j(t)}{2Q_j(t_0)}.          \tag{7}
$$
The remaining terms in (4) are bounded for every competitor. For $j=2$ take $t_0=\pi/n_2$ since $Q_2=h_1(c_2-1)$. For all odd frequencies the two zeros $\pi/n,\pi/n+\pi$ suffice between them. In (3) the first term changes sign and is nonzero there, while the products are unchanged. With each gap at least two, $Q_j$ has sine-one coefficient $-\lambda_1$, and degree at most $2n-2$. It cannot vanish on the whole grid $k\pi/n$, by discrete sine orthogonality. This proves the stated pair-only cases. If the result is interior, subtract the known terms in (4) and divide by $1-\lambda^2$ to obtain the next absolute frequency. At a terminal no further layer can be reached.


## 4. Which higher frequencies are already fixed?

Assume (7) is unavailable. The difference of (4) for two candidates, multiplied by $S_j$, shows that
$$
 S_j(t)\left[(1-\lambda^2)D(t)-(1-\tilde\lambda^2)\widetilde D(t)\right]
$$
has no harmonics above $n+p$, since the rest consists of (3) and $S_j c_{j-1}$. If $d_u$ is the difference of the two weighted cosine masses at $u>p$, the sine coefficient at $n+u$ is $(d_u-d_{u+2n})/2$. The sequence tends to zero, so $d_u=0$ for every $u>p$. This argument excludes even an infinite high-energy tail. It also gives a constructive way to find the masses by telescoping from infinity, or directly by Fourier coefficients when the data are finite trigonometric polynomials after restoring the factor $S_j$.

Consequently the higher frequency mass is exactly the same as in the reference. The reference places all its next mass there, or none anywhere at a terminal. A competitor can have additional weighted next mass only at $1,\ldots,p$. Its total is $\lambda^2-\tilde\lambda^2\ge0$. The term at $p$ in (4) can be absorbed into the coefficient of $c_{j-1}$. The problem is the possible presence of **lower** frequencies, which can mask a change in the signed term.

## 5. One further static observable at a problematic step

Take a real even trigonometric polynomial $f$ with coefficients
$$
 z_u=\int_0^{2\pi} f(t)\cos(ut)\,\frac{dt}{2\pi},
 \quad z_0=0,\quad
 z_u=u\quad (1\le u<n+p),\quad
 z_{n+p}=
 \begin{cases}
  n-p & j\text{ odd},\\
 -(n-p)&j\text{ even}.
 \end{cases}                                                                    \tag{8}
$$
Higher coefficients vanish. Equivalently $f(t)=2\sum_{u>0} z_u\cos(ut)$. Use $T_f=\int f(t)R_t\,dt/(2\pi)$ and its $(2j+2)$nd moment. This moment is a limit of the specified finite-sum data by strong continuity and uniform bounds on the Riemann sums. The use of a limit in the unrestricted model matters. Unrestricted high frequencies can alias a chosen finite quadrature.

To see what (8) does, write $x_{i,t}=X_{ic}\cos(n_it)+X_{is}\sin(n_it)$ and similarly $y_{i,t}=Y_{ic}\cos(n_it)+Y_{is}\sin(n_it)$. Each coefficient vector is unit. In the energy basis these columns are
$$
 X_{ic}=(a_i,b_i),\ X_{is}=(-i_{\mathbb C}a_i,i_{\mathbb C}b_i),\quad
 Y_{ic}=(i_{\mathbb C}b_i,-i_{\mathbb C}a_i),\ Y_{is}=(b_i,a_i).
$$
Thus $\langle Y_{ic},X_{ic}\rangle=\langle Y_{is},X_{is}\rangle=0$ and the crossed inner products are $-\sqrt{1-\lambda_i^2}$ and $+\sqrt{1-\lambda_i^2}$ respectively. The two $X$ columns need not be complex orthogonal.

The forward link from a layer at frequency $v$ to one at $u$ is a sum of a cosine outer product $X_cY_c^*$ and a sine outer product $X_sY_s^*$ with coefficients
$$
      d_c(u,v)=\frac{z_{|u-v|}+z_{u+v}}2,\qquad
      d_s(u,v)=\frac{z_{|u-v|}-z_{u+v}}2.                                       \tag{9}
$$
This follows by integrating $|x_{i,t}\rangle\langle y_{i-1,t}|$. The first link just maps $g$ to $z_1 X_{1c}$. The top vector in $T_f^i g$ therefore alternates between a real multiple of $X_{ic}$ at odd $i$ and $X_{is}$ at even $i$. Its scalar multiple never vanishes through layer $j$. Indeed earlier coefficients in (9) are both nonzero by (8), and every earlier layer has both signs present.

Let $\chi$ denote the selected column at $j$ and $\bar\chi$ the other one. At the last identified link, (8) gives
$$
             d_{\bar\chi}(n,p)=0,\qquad d_\chi(n,p)=n-p.
$$
The top of $T_f^j g$ is $aX_{j\chi}$ with a **known** real $a\ne0$ independent of $\lambda$. All the rest of $T_f^j g$ is confined to layers through $j-2$, by the alternating layer structure. Applying $T_f$ once more to this rest stays in the earlier layers. The backward image of $aX_{j\chi}$ there is $a(n-p)Y_{j-1,\chi}$, entirely independent of $\lambda$. This uses the vanishing other column. It avoids silently treating the two $X$ columns as orthogonal.

What remains is perpendicular to the prefix through $j-1$ and has squared norm
$$
                 a^2(1-\lambda^2)
                   \sum_{u\ge1} p_u\,d_{\bar\chi}(u,n)^2,                       \tag{10}
$$
where $p_u$ are the absolute masses of the next unit vector. Indeed the remaining image is the translate integral of $x_{j+1,t}$ times $f(t)$ and the opposite trigonometric component from $\langle y_{j,t},X_{j\chi}\rangle$. Evaluate its norm separately in each spectral subspace. Equation (10) also holds if the next vector happens to have some overlap with $y_j$. Its orbit is still perpendicular to the **earlier** layers. A terminal gives zero. The known part and (10) sum to $\|T_f^{j+1}g\|^2$ after squaring the known part.

The higher weighted masses in (10) already agree by section 4. The term at $u=p$ has coefficient zero. For every $1\le u<p$, $d_{\bar\chi}(u,n)$ is nonzero since $n-u$ and $n+u$ give different positive coefficients in (8). The reference has no such lower mass. By positivity neither does the competitor. Thus the entire extra mass is at $p$. Substituting back into (4) cancels that mass against the change in $\lambda^2 c_{j-1}$, leaving
$$
                       2(\lambda-\tilde\lambda)Q_j=0 .
$$
By section 3 the signs and weights at $j$ coincide. This also excludes any extra mass at $p$. Iterate until the terminal. The last $x_d$ is an eigenvector, so the span already reached reduces both the group and the reflection. This proves uniqueness and the stated reconstruction.

The procedure is constructive. In an exceptional step (10) and the recovered higher masses test for zero weighted lower contribution. With the reference promise, eliminate the next mass at $p$ by using its value $1-\lambda^2$ minus the recovered higher mass. Then (4) is linear in $\lambda$ with nonzero coefficient function. Once a full candidate has been reconstructed, it can be checked against all the original data if membership was not promised. Nothing guarantees numerical stability close to a vanished transmission.

## 6. Why the degree and the first differing record length are sharp

Reverse the sign of the **last** energy, leaving all earlier ones unchanged. Each question in reflection form interchanges the even and odd layer subspaces, so odd reflection moments vanish even for ordered products. A product of length at most $d-1$ applied to $g$ never reaches layer $d$. At length $d$ the part that reaches it is a real multiple of the last $x_{d,t}$ because every intermediate crossing $\langle y_{i,s},x_{i,t}\rangle$ is real by (1). All lower components agree. The real inner products of top vectors are unchanged by reversing the sign of that frequency. Split any word of even length at most $2d$ in half to conclude real ordered agreement through $2d+1$. This suffices for identical probabilities of all answer strings through $d+1$, by idempotence of the last projection.

At length $2d+2$ equation (6) gives an alternating real moment difference of $4 B S_d Q_d$, choosing the positive last sign first. This is nonzero at some lag since the product of finitely many nonzero trigonometric polynomials is not identically zero. For an actual experiment, alternate the two labels for $d+2$ questions, record the signs of the first and last answers and multiply them. The intervening unrecorded questions act on an observable $C$ by $C\mapsto(C+R C R)/2$. The first signed question acts by $C\mapsto(RC+CR)/2$. Expanding this real score, the unique longest conjugation choice produces $\operatorname{Re}\mu_{d+1}$ with coefficient $2^{-d}$. All shorter terms agree. The mean product therefore differs by $2^{-d}\cdot4 B S_d Q_d$. Every opposite sign convention gives the same absolute gap.

One consequence is worth emphasizing. The signed energy of a *new* excitation can become identifiable one layer later than its absolute frequency even when all the earlier energy lines have been reconstructed. A single scalar time coordinate can support a hierarchy of separately testable sign questions. This differs from an ambiguity in the overall sign convention for time.


## 7. Exact failure of pair-only data

Use these two choices in the swap construction. Repeated frequencies in the second device are represented by independent orthogonal vectors.

| Device | Frequencies, in reach order | Imbalances |
|---|---|---|
| Eight levels | $1,2,3,4$ | $1/3,0,-1/3,1$ |
| Ten levels | $1,2,3,4,1$ | $1/3,0,-1/3,-1/3,1$ |

At $j=4$, $Q_4(t)=\sin(4t)(\cos t-\cos(3t))/3$. In (4) the smaller system gives $\cos(3t)+2(\cos t-\cos(3t))/3$. The larger gives
$$
 \frac19\cos(3t)+\frac89\cos t-\frac29(\cos t-\cos(3t)).
$$
These are identical. All earlier real pair moments agree by (6), and the odd ones vanish by the layer parity. With just two reflections each ordered product reduces by cancellation to an alternating one. Thus the real moments of every two-label weighted sum agree through degree eleven. The statement remains true after adding a multiple of the identity.

For (8), take $z_1,\ldots,z_7=(1,2,3,4,5,6,-1)$. The square of the top multiplier at layer four is $(8/9)^2\cdot 9=64/9$ by the successive links. The last extra contribution (10) in the larger device is
$$
                 \frac{64}9\cdot\frac89\cdot4^2=\frac{8192}{81}.
$$
That is exactly the tenth moment gap. It refers to the unnormalized observable just specified. It is not a probability. All frequencies here have absolute value at most four. For this example one may realize the integral by averaging over sixteen equally spaced labels with weights $f/16$ since the integrand has Fourier degree at most fifteen. This finite quadrature assertion is restricted to these devices.

## 8. What was already known

The factorization at a fixed lag belongs to classical unitary spectral theory. [Simon’s review of CMV matrices](https://doi.org/10.1016/j.cam.2006.10.033) describes the unitary counterpart of Jacobi matrices. [Cantero, Grünbaum, Moral and Velázquez](https://arxiv.org/abs/0901.2244) develop the relation to quantum walks. [Grünbaum, Velázquez, Werner and Werner](https://arxiv.org/abs/1202.3903) connect monitored return amplitudes to Schur functions, and [Bourgain et al.](https://arxiv.org/abs/1302.7286) extend the approach to returning subspaces. The Schur step, first-return expansion and the two-factor walk construction in isolation are established methods. In (5) the return decomposition is a mathematical calculation. Monitoring those returns is not part of the input.

The extra question here is how to recover the common translating generator and reflection from **real, symmetrized** data across a family of lags. At a fixed lag the complex return sequence is unavailable. The signs missing at that lag change the next real return law. Equations (3)–(10), the sufficiency and sharpness of the degree threshold, and the explicit pair-only obstruction are the candidate results of this study. See also the broader comparison in [ORIGIN](ORIGIN.md#4-how-this-relates-to-earlier-results) and the distinct problem for a given ground state in [RECORDS](RECORDS.md). This is not a claim to have ruled out an equivalent result elsewhere.


## 9. Verification and scope

The [exact and numerical checks](verification/harmonics.py) use two independent coordinate systems. The first uses a scaled energy basis and rational arithmetic. It multiplies Laurent polynomials for the actual reflection product. It checks every Fourier coefficient for section 7 and verifies the sharp degree change on 18 more spectra from two to ten layers. The other builds unscaled complex matrices directly. It tests the isolated quantities in (4) and (10) on 400 finite completions, including random action on additional levels and repeated frequencies, and checks the first/last score by propagating the discarded-answer channels. These are checks of a proof, not a search over all operators.

**Lean coverage.**

* [ChainReturns](ModularTime/ChainReturns.lean), [ChainSite](ModularTime/ChainSite.lean) and [ChainBond](ModularTime/ChainBond.lean) derive the renewal equation for actual alternating linear maps and the first-return step from row and column equations on the active subspace. [ChainJet](ModularTime/ChainJet.lean) and [ChainPrefix](ModularTime/ChainPrefix.lean) propagate the first two coefficients that can differ through any shared prefix. [ChainRead](ModularTime/ChainRead.lean) takes the real part, without assuming the imaginary moments are measured.
* [ChainBand](ModularTime/ChainBand.lean) and [ChainSignal](ModularTime/ChainSignal.lean) prove the frequency bound and non-cancellation. In the latter file the successive signal update uses $Q_{j+1}=Q_j+h_j(r_{j-1}-r_{j+1})$, obtained by subtracting (3) at adjacent indices. [ChainFrame](ModularTime/ChainFrame.lean) propagates the orientation convention and density of usable lags. The overall sign $e_{j-1}$ is folded into both sides of (4).
* [ChainCoefficients](ModularTime/ChainCoefficients.lean) and [ChainTail](ModularTime/ChainTail.lean) use integration and summable real series to prove high-frequency equality without a cutoff. [ChainProbe](ModularTime/ChainProbe.lean) and [ChainResolve](ModularTime/ChainResolve.lean) prove recovery from (4) and the weighted remainder (10). [ChainTheorem](ModularTime/ChainTheorem.lean) combines the local equations with this inversion in `Common.reconstruct` and proves alternating real disagreement for unequal terminal signs in `Common.terminal`.
* These are formal results with explicit inputs. The physical decomposition of an arbitrary stationary competitor into the sites, the translation integral yielding (10), assembling the whole reachable equivalence by induction, and the last measurement protocol still use the written argument. There is no single Lean declaration taking an undated table and returning a classified Hamiltonian.

