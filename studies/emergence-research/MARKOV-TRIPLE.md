# The two-frequency case needs the right correlation

This note proves (4) in [MARKOV-GAP](MARKOV-GAP.md). We have two distinct positive frequencies, a simple occupied level with a known two-sided gap, and a budget of three ordinary binary questions per run. The numerical challenge is to detect a small **weight** on the opposite sign of an energy. Squaring a residual of the order of the weight would give a fourth power in its **amplitude**. A correlation involving all three settings restores second order.

## 1. A measurable statistic

Write $R=R_0$, $X=Rg$, $x_s=U_sX=R_s g$ and $G=|g\rangle\langle g|$. Use inner products linear in their second argument. Let
$$
 a(s)=\mathbb E_{0,s}(\sigma_1\sigma_2),\qquad
 T(r,s)=\mathbb E_{r,0,s}(\sigma_1\sigma_3).
$$
In the second experiment we keep the physical intervention at the middle setting even though its answer is ignored. Define
$$
       B(r,s)=2[T(r,s)-a(r) C(s)-C(r)a(s)+C(r) C(s)].                               \tag{1}
$$
This is a known affine combination of ordinary record probabilities. All measurements below can fit in any fixed interval of positive length by a common translation. The target has $B=0$.

Put $\mathcal A=\{\pm\omega_1,\pm\omega_2\}$. Form a finite set $\mathcal D$ containing $\mathcal A$ and all $b+c-d$ for $b,c,d\in\mathcal A$, merging coincidences. Choose finitely many dates $s\in S$ and complex numbers $h_b(s)$ for $b\in\mathcal A$ such that for all $a\in\mathcal D$,
$$
       \sum_s h_b(s)e^{-ias}=\mathbf1_{a=b},\qquad
       \sum_s s h_b(s)e^{-ias}=0,\qquad h_{-b}=\overline{h_b}.                       \tag{2}
$$
For example take $2|\mathcal D|$ consecutive multiples of a small step for which the distinct phases stay distinct. The conditions are value and first-derivative interpolation at distinct nonzero points by a polynomial of degree below $2|\mathcal D|$. The homogeneous problem has more zeros counted with multiplicity than the degree, giving existence and uniqueness. Conjugation gives the last identity. One can equally use an overdetermined menu of dates. The derivative conditions remove the first-order effects of small energy offsets.

For each $i$ use either $b=\omega_i$ or $b=-\omega_i$ and compute
$$
      F_i=\operatorname{Re}\sum_{r,s\in S}\overline{h_b(r)}\,h_{-b}(s)\,B(r,s),
                            \qquad F=F_1+F_2 .                                     \tag{3}
$$
Switching $b$ conjugates the sum. Thus (3) requires **no knowledge of the signs in the device**. The complex filters are classical weights. Add to $Q$ the nonnegative terms of Test I for the pairs $0,s$ on the empty prefix for $s\in S$. We still call the result $Q$. There are no terms of depth greater than three.

## 2. Size of the signal

We retain $\eta=\sqrt Q$ and the choice of signs of [MARKOV-GAP](MARKOV-GAP.md#2-which-sign-creates-a-particle). Put $\delta=\max_i\|D_i^*g\|$ after that choice. So far we have $\delta=O(\sqrt\eta)$. Choose disjoint small bands around the distinct assigned one- and two-letter energies and zero, with the band at zero narrower than the gap. Use $X_a$ for the projection of $X$ onto the band at $a\in\mathcal A$, and $w_a=\|X_a\|^2$. For $e=e_i$, $f=e_j$ with $j\ne i$ we claim
$$
          F_i=-\tfrac12(1+\mathbf1_{f=-3e})\,w_e w_{-e}
                       +O(\delta\eta+\eta^2).                                      \tag{4}
$$
In particular the possible resonance **increases** the leading coefficient. Nothing in (2) requires noncoincident sums beyond merging them.

At zero the anchor expansion and (3) of [MARKOV-GAP](MARKOV-GAP.md#1-approximate-energy-assignments) show
$$
  X_e=\sqrt{p_i}D_i g+O(\eta),\qquad X_{-e}=\sqrt{p_i}D_i^*g+O(\eta).
$$
The remainder of $X$ outside the four bands has norm $O(\eta)$, and $\|(H-a)X_a\|=O(\eta)$ on each band. Thus $w_e$ is bounded below for small error, and $\sqrt{w_{-e}}=\sqrt{p_i}\|D_i^*g\|+O(\eta)$. Equation (4) implies
$$
                   F\le -c_0\delta^2+C_0 Q                                        \tag{5}
$$
by absorbing the product $\delta\eta$ into a fraction of the negative square and a constant times $\eta^2$. All quantities on the left and $\delta$ are bounded on the whole device class. Increasing $C_0$ therefore makes (5) global. Choose $K\ge C_0+1$. Then $KQ-F\ge Q+c_0\delta^2$, with target zero. The bit encoder of [MARKOV-ROBUST](MARKOV-ROBUST.md#one-output-bit) applies to this single affine expression, treating constants as events of probability one. This proves **existence** of a one-bit score at the improved rate. The two separate statistics $Q,F$ implement the bound with $Q+|F|$ without needing the value of $C_0$ or $K$.

## 3. What the ignored answer measures

Put
$$
          d_s=R x_s+U_s R U_{-s}X-2 C(s)g,\qquad z_s=(I-G)d_s .
$$
By the extra terms of Test I, $\|d_s\|=O(\eta)$ on $S$. Its component along $g$ is $2(a(s)-C(s))g$ since $a(s)=\operatorname{Re}\langle X,x_s\rangle$. In particular $a(s)=C(s)+O(\eta)$ there. The middle intervention sends an observable $A$ to $(A+RAR)/2$ when the sign is ignored. Summing the first sign against its outcome gives
$$
     2T(r,s)=\operatorname{Re}\langle R x_r,R x_s+U_sR U_{-s}X\rangle .
$$
As a result
$$
     B(r,s)=\operatorname{Re}\langle R x_r,z_s\rangle
                    +2(a(r)-C(r))(a(s)-C(s)).                                       \tag{6}
$$
The final term is $O(\eta^2)$. It is important that (1) is linear in the unknown probabilities even though (6) contains a product.

Write $Y_a=R X_a$ and $Z_b=\sum_s h_b(s) z_s$. Filtering $R x_r$ at $b$ gives $Y_b+O(\eta)$, by the band bounds and (2). Each $Z_b$ is $O(\eta)$. Applying the real part in (6) **before** the two complex filters gives two contributions,
$$
   F_i=\tfrac12\operatorname{Re}
        [\langle Y_e,Z_{-e}\rangle+\overline{\langle Y_{-e},Z_e\rangle}]
                    +O(\eta^2)
       =\tfrac12\operatorname{Re}\langle Y_e,Z_{-e}\rangle+O(\delta\eta+\eta^2).        \tag{7}
$$
The last step uses $\|Y_{-e}\|=O(\delta+\eta)$. This is why the real data suffice.

## 4. Isolating the top energy

Let $\nu=e+f$ and let $W$ be the projection of $Y_e$ onto its band. Directly from (1)–(3) of [MARKOV-GAP](MARKOV-GAP.md#1-approximate-energy-assignments),
$$
\begin{array}{c|c|c}
 \text{vector} & \text{component on }g & \text{other possible bands up to }O(\eta)\\ \hline
 Y_e   & w_e g & e+f,\ e-f\\
 Y_{-e}& w_{-e}g & -e+f,\ -e-f .
\end{array}
$$
Indeed same-mode squares cost $O(\eta)$ and the zero-energy products are multiples of $g$ to that accuracy. The component along $g$ is exact since $Rg=X$. The two rows have disjoint nonzero bands. In the first row the component at $e-f$ has size $O(\delta+\eta)$ because $D_j^* D_i g=-D_iD_j^* g+O(\eta)$. The component at $\nu$ satisfies $\|(H-\nu)W\|=O(\eta)$ by its assigned two-letter product and the bounded band width. Hence
$$
  Y_e=w_e g+W+O(\delta+\eta),\qquad
  \langle W,Y_{-e}\rangle=-w_e w_{-e}+O(\delta\eta+\eta^2).                           \tag{8}
$$
For the second identity use $\langle Y_e,Y_{-e}\rangle=\langle X_e,X_{-e}\rangle=0$. The leftover $e-f$ part of the first row has overlap at most its norm times $O(\eta)$ by the second row. Discarding it by its norm alone would lose the desired estimate.

We can replace $Y_e$ by $W$ in (7) at error $O(\delta\eta+\eta^2)$ since $Z_{-e}$ is orthogonal to $g$. Furthermore $RW=X_e-w_e X+O(\delta+\eta)$. Consequently when evaluating
$$
    \langle W,z_s\rangle
     =\langle RW,U_sX\rangle+\langle U_{-s}W,R U_{-s}X\rangle                        \tag{9}
$$
we can discard $X$ outside the four bands at cost $O(\delta\eta+\eta^2)$. For the second term, first replace $U_{-s}W$ against this tail by $e^{i\nu s}W$ to error $O(\eta^2)$, using its band estimate.

For each retained $X_a$ the two terms of (9) are
$$
   e^{-ias}(\langle W,Y_a\rangle+s b_a)
        +e^{-i(\nu-a)s}(\langle W,Y_a\rangle+s b'_a)+O(\delta\eta+\eta^2) .                      \tag{10}
$$
Here $b_a,b'_a$ are independent of $s$. To justify the quadratic remainder carefully, expanding both moving vectors to first order in vector norm alone could cost $O(\eta)$ in the remainder. Instead use scalar matrix elements. For the term involving $X_a$, the test vector $RW$ is a linear combination of $X_e,X$ to $O(\delta+\eta)$. Against the small remainder the first-order Taylor error in norm is bounded by $O(\eta)$, giving an additional $O(\delta\eta+\eta^2)$. Against $X_a$ itself, $|e^{iy}-1-iy|\le y^2/2$ gives $O(\eta^2)$ by the squared band estimate. For the term involving $W$ in the second scalar product, the component of $Y_a$ in the $\nu$ band is a multiple of $W$ up to $O(\delta+\eta)$. To see this, the other strong column $Y_f$ has its $\nu$ component opposite to $W$ to $O(\eta)$ by the distinct-mode anticommutator, and weak columns have norm $O(\delta+\eta)$. Now use the same argument for the expansion of $U_{-s}W$. The cross product of the two first differences costs $O(\eta^2)$. Thus in (10) the overall remainder, including these small test-vector terms, is $O(\delta\eta+\eta^2)$ uniformly on the finite set.

The filter $h_{-e}$ kills both first derivatives. It selects $a=-e$ in the first summand. In the second it requires $a=2e+f$. Among $\pm e,\pm f$ this can occur only for $a=-e$ when $f=-3e$, since the absolute frequencies are positive and distinct. Equations (7)–(10) now prove (4).


## 5. A family on which the extra statistic matters

Let $a,b$ have nonzero distinct absolute values, $A=\sqrt p$, $B=\sqrt{1-p}$ with $0<p<1$. Take three even vectors $g,d,h$ of energies $0,a+b,b-a$ and three odd vectors $l,m,n$ of energies $a,b,-a$. For small $\theta$ define
$$
   x=l\cos\theta+n\sin\theta,\quad z=-l\sin\theta+n\cos\theta,\quad
   v=-B x+A m,\qquad \tan\phi=\tan\theta/B,\quad\phi(0)=0.
$$
Let $R$ interchange the even basis with this orthonormal triple of odd vectors, in order,
$$
            A x+B m,\quad v\cos\phi+z\sin\phi,\quad v\sin\phi-z\cos\phi .
$$
Then $X=Rg$ has weights $p\cos^2\theta,1-p,p\sin^2\theta$ at $a,b,-a$. All pair laws are exactly as predicted. The odd symmetry gives zero expectation to every odd word. The level zero is isolated and simple for the entire family.

Why is the squared test insensitive? In the odd columns, to first order, the reflected images are
$$
\begin{aligned}
 Rl &= A g-B d+O(\theta^2),\\
 Rm &= B g+A d+(A/B)\theta h+O(\theta^2),\\
 Rn &= A\theta g+(A^2/B)\theta d-h+O(\theta^2).
\end{aligned}
$$
For $Y_j=R X_j$ the $d$ components from $a,b$ are opposite up to $O(\theta^2)$, and the component from $-a$ there is $O(\theta^2)$. The $h$ components from $b,-a$ are opposite up to $O(\theta^2)$, and the component from $a$ vanishes. Since the even energies are the respective sums, $d_s=O(\theta^2)$ uniformly. Simultaneous translation gives the same estimate for every pair of dates. On any first vector $x_u$, the action of $R_s$ is a sum of the harmonics $\pm a,\pm b$ in $s$ up to $O(\theta^2)$. Indeed the only entry with an unlisted difference that might contribute is $n\to d$, whose coefficient on $x_u$ is $O(\theta^2)$. This proves the same order for the interpolation residual on each prefix of length at most one. Thus $Q=O(\theta^4)$.

In contrast, (4) gives
$$
           F_1=-\tfrac12(1+\mathbf1_{b=-3a})p^2\theta^2+O(|\theta|^3),
                     \qquad F_2=O(|\theta|^3).
$$
Here the sign is the one continuous from $\theta=0$, and the small columns have norm $O(|\theta|)$ by the exact four-frequency interpolation at the first layer. This example distinguishes the two tests. It does not claim an impossibility result for all other three-question tests.

[The matrix checks](verification/markov_robust.py) calculate (1) both from the operators and from the eight measured probabilities, check the two residual identities, compare the resonance and nonresonance coefficients and test the degeneracy limit from [MARKOV-ROBUST](MARKOV-ROBUST.md#5-why-shorter-tests-fail). At $\theta=0.005$, $p=0.37$ the ratio $-F_1/(w_a w_{-a})$ is $0.50000734$ for $(a,b)=(1,2)$ and $1.00000734$ for $(1,-3)$. Its limiting values are $1/2$ and $1$. These are deterministic calculations. The numerical quadrature in this check does not realize the continuous timing assumption against unbounded rivals.

