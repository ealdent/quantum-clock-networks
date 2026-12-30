# A sharp reconstruction from the first and last ordinary answers

Apply several binary projections to a stationary state, **discard every intermediate answer**, and retain just one bit saying whether the first and last answers agree. The intermediate questions are physically performed. How much of a hidden clock can this experiment identify?

For the increasing-frequency chain of [HARMONICS](HARMONICS.md#1-statement), the answer is the whole reached clock, with **sharp maximum length $d+2$** for $d$ layers. A family of carefully chosen intermediate settings separates a signed energy from every possible higher-layer contaminant. It also resolves the example where the static distributions using any two settings at a time were insufficient.

## 1. Statement and measurement

Take the reference with $1=n_1<n_2<\cdots<n_d$ positive integers, $d\ge2$, $|\lambda_i|<1$ for $i<d$, $\lambda_1\ne0$, $\lambda_d=\pm1$. Use the swaps $R y_{i-1}=x_i$, $R x_i=y_{i-1}$ with $y_0=g$ and the rotation convention
$$
 U_t\big|_{(x_i,y_i)}=
   \begin{pmatrix} f_i(t) & s_i(t)\\ -s_i(t)&\bar f_i(t)\end{pmatrix},
 \quad f_i(t)=\cos(n_i t)-i\lambda_i\sin(n_i t),\qquad
 s_i(t)=\sqrt{1-\lambda_i^2}\sin(n_i t).                                             \tag{1}
$$
At a terminal there is just $x_i$. Read $R_t=U_t R U_{-t}$, using unitaries $U_t=e^{-itH}$ and the Lüders update. The rival has the same type of experiment from a stationary unit $g$ at **simple** energy zero, with arbitrary self-adjoint generator and arbitrary binary projection. There is no other rank, spectral or dimension bound. No return test, knowledge of phases, linear combinations of physical questions, or output other than agreement of the first and last signs is needed.

**Theorem.** In calibrated units, at most $5d+1$ exact agreement probabilities of lengths at most $d+2$ suffice to identify the reachable generator and binary question up to unitary or simultaneous complex conjugation. A specified reference determines the experiments in advance. Given the family promise, one may also reconstruct adaptively without knowing the integers, imbalances or length beforehand. Arbitrarily many experiments with at most $d+1$ questions cannot in general do so, even if one retains every intermediate sign and allows feedback. The count is of scalar probabilities. A small absolute error at each tuple need not suffice without more timing or bandwidth assumptions.

For the complete unlabelled tables take the two-answer correlation as a real Gram matrix. The reference gives the full circle with scalar product $\cos(t-s)$. As in [HARMONICS, section 2](HARMONICS.md#2-the-first-layer-and-the-next-unknown-vector), the rival's translations then act by rotations at some fixed nonzero rate. This recovers the parameter up to speed, origin and reflection. The finite count assumes the calibrated dates themselves are available.

## 2. What the one bit gives

The expectation of the product of the first and last signs is twice the agreement probability minus one. At dates $r_0,\ldots,r_{j+1}$ denote this expectation by $L$. The first signed operation acts on observables as $B\mapsto(R_{r_0}B+B R_{r_0})/2$. Each ignored answer acts as $B\mapsto(B+R_{r_i}B R_{r_i})/2$. Thus
$$
   2^j L = \sum_{I\subseteq\{1,\ldots,j\}}
       \operatorname{Re}\langle g,R_{r_0}R_{i_1}\cdots R_{i_h} R_{r_{j+1}}
                                   R_{i_h}\cdots R_{i_1}g\rangle,                    \tag{2}
$$
where $i_1<\cdots<i_h$ enumerate $I$ and $R_{i_a}$ in this formula means $R_{r_{i_a}}$. The term using all intermediate dates will carry the new information.

Suppose layers through $j-1$ are known, and the current $x_j=R y_{j-1}$ is known to have just the absolute frequency $n_j$. Its sign imbalance is unknown. Since $n_j$ is higher than the previous frequencies, its full orbit is orthogonal to the prefix. Write $x_{j+1}=R y_j$ if interior. By unitarity it is orthogonal to all the earlier swap pairs, including $x_j$ and $y_{j-1}$. It need not yet be orthogonal to $y_j$. Its translates stay perpendicular to layers through $j-1$.

Every term of (2) except the longest one is then computable. Here is the needed word bound. Split an even word of length at most $2j$ in half and form the inner product of the two half words on $g$. After $h\le j$ applications the highest possible component is a **real** multiple of $U_r x_h$ at the last setting $r$. There is only one path to that layer, with real coefficients $-s_i$ in the moving frame. The lower terms use only known layers. This follows by multiplying (1) and applying the swaps at each step. At $h=j$ the real part of the inner product of the two highest vectors uses $\operatorname{Re} f_j$ only. All terms in (2) have even length, so the argument covers all the subtractions. One may calculate them on a temporary chain terminated at $j$ with either sign.

## 3. Initiating the induction, including the only use of simplicity

Write $\tau=\pi/\sqrt{17}$ and $\sigma=\pi/\sqrt{19}$. Knowing a real autocorrelation at $u,2u$ equal to $\cos(nu),\cos(2nu)$ makes the spectral expectation of $(\cos(uH)-\cos(nu))^2$ zero. Do this for $u=\tau,\sigma$. The only common solutions of
$$
        x=\pm n+2m\sqrt{17}=\pm n+2l\sqrt{19},\qquad m,l\in\mathbb Z
$$
are $\pm n$, by rational independence of $1,\sqrt{17},\sqrt{19}$. This argument works even against a continuous spectrum of unbounded extent. The two-answer expectation at $0,t$ is $\operatorname{Re}\langle Rg,U_t Rg\rangle$. Four pair probabilities therefore identify the first absolute frequency one, and give $Rg\perp g$.

For a triple at $0,t,0$ let the first–last expectation be $L_3(t)$. Equation (2), or [the squared-vector computation](HARMONICS.md#2-the-first-layer-and-the-next-unknown-vector), gives
$$
         V(t)=\frac{2(L_3(t)-\cos^2 t)}{\sin^2 t}
             =(1-\lambda_1^2)(1-\operatorname{Re}\langle x_2,U_t x_2\rangle).        \tag{3}
$$
A terminal first layer would give zero, excluded by the reference. To see the formula, $L_3=(1+\operatorname{Re}\langle g,(R R_t)^2g\rangle)/2$. Expanding $\|(R+R_t)^2g\|^2$ gives the same fourth moment as the calculation using $(R+R_t)^2g=2(1+\cos t)g-s_1(t)(x_2-U_t x_2)$.

Use six values $t=u,2u,3u$ for $u=\tau,\sigma$. The nonnegative polynomial $(1-y)(y-\cos(n_2u))^2$ has a cosine expansion at $y=\cos(ux)$ using the constant and first three harmonics. It vanishes at $y=1$, so this is a linear combination of $1-\cos(lux)$ for $1\le l\le3$. Its integral in the measure of $x_2$ times $1-\lambda_1^2$ is zero by (3). The same two-lattice intersection now allows just $0,\pm n_2$. **Simplicity** excludes zero since $x_2\perp g$. This determines $\lambda_1^2$ by (3). Choose $\lambda_1>0$ using the allowed common conjugation. If reconstructing from the family promise, fit the unique positive integer and weight satisfying the six equations, for example by enumeration with exact equalities. The uniqueness follows from the same argument. This completes the base case.

## 4. An intermediate setting that isolates the sign

Take $j\ge2$, $r_j=0$, $r_{j+1}=t$ and let $q_i=r_i-r_{i+1}$ for $0\le i<j$. Define
$$
  A=R_{r_j}\cdots R_{r_1}g,\qquad B=R_{r_j}\cdots R_{r_1}R_{r_0}g .
$$
The longest real term of (2) is $\operatorname{Re}\langle B,R_t A\rangle$. In $A$ the highest part is $a x_j$, and just before the last step of $B$, in the frame of $r_{j-1}$, the highest part is $b x_j$, where
$$
          a=\prod_{i=1}^{j-1}(-s_i(q_i)),\qquad
          b=\prod_{i=0}^{j-2}(-s_{i+1}(q_i)).
$$
All other terms before that last step are in layers through $j-2$, with $g$ counted as layer zero. They are known. Thus
$$
        B=B_0+b f_j(q_{j-1})y_{j-1}-b s_j(q_{j-1})x_{j+1}.                         \tag{4}
$$
Here $B_0$ is known, in layers through $j-1$, and independent of the unknown parameters. Terms with $s_j$ are simply absent at a terminal.

**Choose $t=\pi/n_j$.** Now $R_t x_j=-U_t y_{j-1}$. Therefore $R_t A$ lies entirely in the known prefix and is independent of the current imbalance, with the top contribution $-a U_t y_{j-1}$. The last term of (4) is orthogonal to it. Put
$$
                       Y=\langle y_{j-1},R_t A\rangle .
$$
The unknown part of the real measured term is just
$$
                   - b\sin(n_j q_{j-1})\operatorname{Im}Y\ \lambda_j.                 \tag{5}
$$
It remains to prove that we can make the coefficient nonzero using only known parameters. This is the point at which a nonalternating choice of dates helps.

### A choice that avoids all cancellations

For $j=2$ the vector $A$ has components $f_1(q_1)g-s_1(q_1)x_2$. Thus
$$
           \operatorname{Im}Y=2\lambda_1\sqrt{1-\lambda_1^2}
                                      \sin(q_1)\sin t .
$$
For $j\ge3$ first set **$q_2=\pi/n_2$**. The same two-step vector in its own frame, followed by this third step, becomes
$$
                         f_1(q_1)x_1+s_1(q_1)y_1 .
$$
The third step sends $x_2$ to $-y_1$ and sends $g$ to $x_1$. There are now exactly enough remaining steps, counting $R_t$, to go straight up from layer one to layer $j-1$. Any downward move misses that layer. Define $q_j=-t$. The first ascent has coefficient $-s_1(q_3)f_1(q_1)+\bar f_1(q_3)s_1(q_1)$, with imaginary part $2\lambda_1\sqrt{1-\lambda_1^2}\sin(q_1)\sin(q_3)$. The remaining ascents and the last frame change therefore give
$$
 \operatorname{Im}Y=
       2\lambda_1\sqrt{1-\lambda_1^2}\sin(q_1)\sin(q_3)
          \left(\prod_{h=4}^{j} -s_{h-2}(q_h)\right)(-s_{j-1}(t)).                    \tag{6}
$$
The product is one if empty. For $j=3$, $q_3=-t$ is already fixed. For larger $j$ the last step at $-t$ has a nonzero sine, because every earlier positive frequency is strictly below $n_j$. The same fact gives $s_{j-1}(t)\ne0$. All free increments other than the selected $q_2$ can be chosen to avoid their finitely many relevant zeros on a bounded interval.

At this special point another factor in (5) may vanish. This is why (6) is an **existence calculation**. Keep $t$ fixed and perturb the free increments slightly. The computed nonzero imaginary part persists by continuity, while $b$ and $\sin(n_j q_{j-1})$ are nonzero on a dense open set. The calculation of $Y$ at this $t$ uses only the known prefix and $n_j$. Thus a suitable choice can be made before testing the sign. This proves that **one** more probability determines $\lambda_j$.


## 5. Continuing or stopping

If $|\lambda_j|=1$ the reached space is invariant under the group and the swaps. The experiment has identified the entire clock on it. Otherwise choose the $q_i$ generically so $a b s_j(q_{j-1})\ne0$. Now vary the last lag $t$. The only new component of $R_t A$ is
$$
                         a\,s_j(t)U_t x_{j+1},
$$
since $R_t x_j=\bar f_j(t) U_t y_{j-1}+s_j(t)U_t x_{j+1}$. All other terms lie in the known invariant prefix through $j-1$. By (4), after subtracting the known real terms, the longest term of (2) reduces to
$$
             -ab\,s_j(q_{j-1})s_j(t)\operatorname{Re}\langle x_{j+1},U_t x_{j+1}\rangle .
                                                                                      \tag{7}
$$
This holds even if $x_{j+1}$ has a component on $y_j$. The four lags $\tau,2\tau,\sigma,2\sigma$ have nonzero $s_j$ and determine the next absolute frequency by the argument of section 3. Its strict increase proves the orthogonality to the whole current layer that is needed for the next step. The rival cannot insert any further hidden part at a terminal. Everything reached has been accounted for, and all obtained layers are reachable by taking translates and applying the reflection.

The total count for $d\ge2$ is
$$
                    4+6+(d-1)+4(d-2)=5d+1.
$$
With an unknown target the choice of dates comes from previous exact data. This statement assumes access to equality of the model probabilities as real numbers. The paired lattice argument is not a reliable method for approximate frequency identification over an unbounded search range.

**Lower bound.** Flip the terminal sign only. Every real word of length at most $2d$ agrees by the half-word argument in section 2. Every word of odd length has zero expectation since translation preserves layer parity and each reflection reverses it. For a record of length $N$ the squared branch norm expands into words of length at most $2N-1$, using idempotence of the middle projection. Thus all records through $d+1$ questions agree, branch by branch even with feedback. They differ in (5) at $j=d$. Varying the $d-1$ continuous parameters also gives a worst-case lower bound of $d-1$ scalar probabilities for reconstructing an unknown reference by [the regular-level argument](RETURN-CHAIN.md#5-closing-each-layer-and-both-lower-bounds).

## 6. Why the experiment matters

The one-bit observation is simple. Its controlled interventions are essential. Merely waiting or observing two dates does not perform the intermediate projections. The construction presumes a stationary pure preparation, a known update rule, reproducible labels, and either calibrated settings or the full pair table. It does not extract time from an apparatus that lacks those resources.

The [static reconstruction](HARMONICS.md#5-one-further-static-observable-at-a-problematic-step) must sometimes go beyond real linear combinations on two labels. Equations (5) and (6) give a different way to break the ambiguity, using only projections but allowing more than two settings in the same record. With a detector for the initial ray, [RETURN-CHAIN](RETURN-CHAIN.md) removes the simplicity assumption and permits repeated frequencies at the cost of a different pattern and depth. The extra detector does not have to be used if ordinary records are already available.

The first–last correlation itself and the ignored-outcome map are standard sequential measurement tools, as in [Budroni et al.](https://arxiv.org/abs/1302.6223). [Hamiltonian identification by time traces](https://arxiv.org/abs/1401.5780) and [restricted-access chain reconstruction](https://arxiv.org/abs/0810.2866) are established inverse problems. The specific claim here concerns recovery of both the generator and the projection against arbitrary stationary rivals with a simple prepared level, at the displayed sharp depth. No historical priority is asserted.


## 7. An explicit six-question discriminator

The [eight- and ten-level clocks](HARMONICS.md#7-exact-failure-of-pair-only-data) agree on all two-label real static moments through degree eleven. They also agree on **all** ordinary records through five readings, by the half-word argument through degree eight and parity at nine. For the ten-level clock the fifth layer repeats frequency one but uses independent vectors. The first three interior layers and the fourth absolute frequency are the same in both.

Use, in order, the settings
$$
                         \frac{\pi}{8}(13,9,7,3,0,2).
$$
Keep the event that the first and last signs agree. The eight-level minus ten-level probability is exactly
$$
                              -\frac{8}{729}\sin(3\pi/8).
$$
Indeed $q_0=\pi/2,q_1=\pi/4,q_2=\pi/2,q_3=3\pi/8,t=\pi/4$. Equation (6) gives $\operatorname{Im}Y=-(8/27)\sin(3\pi/8)$ and $b=8/9$. Multiply (5) by the sign-imbalance difference $4/3$, divide by $2^4$ for (2) and by two to obtain an agreement probability. The two probabilities are about $0.382300$ and $0.392439$.

[The numerical checks](verification/endpoints.py) independently sum all 64 branch probabilities and use the discarded-outcome channel. They also test (3), (5), (6) and (7) on 126 completions of known prefixes of lengths through eight, with five arbitrary extra energies, random weights and arbitrary remaining reflection signs. These are deterministic matrix checks with a fixed random seed.

