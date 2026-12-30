# Finite-energy calibration can fail even for bounded-energy predictions

In [the comparison problem](PROBES.md), add a restriction on preparation energy. Fix $q,F>0$. A pure calibration probe $\xi$ must obey
$$
       \langle H^q\otimes I+I\otimes H^q\rangle_\xi\le F .
 \tag{1}
$$
Energies for calibration are measured against the **true** Hamiltonian. An ideal comparison and a unitarily related ideal comparison give yes probabilities within $\epsilon$ on **every** allowed probe. The prediction time $t\ne0$ and the later moment budget $p,E>0$ are fixed. As before, these are two different uses of the system. No access to an unknown clock's actual evolution is assumed in calibration.

**Proposed separation.**

* If one also bounds the Schmidt rank of the calibration probes, the worst prediction error need not tend to zero at all. This holds for **any finite rank limit at each tolerance**, however fast it grows. It holds as well for any finite entanglement entropy limit, for independent preparations, and for arbitrary mixtures of the allowed probes. The two clocks can have **exactly the same ground**. The witness input has bounded energy moments under **both** models. For a sufficiently large fixed prediction budget their outputs can be exactly orthogonal.
* Allow all entangled probes satisfying (1). Then the worst prediction error **does** tend to zero. Below we give an upper rate. The optimal rate in this case is left open.

These statements concern the uniform error as the pair of models varies. The first statement does not give two fixed inequivalent projections with exactly identical probabilities on every product. The second statement does not say that a small finite set of entangled probes suffices.

## 1. A construction using three low energies and a distant completion

Take $k(x)=1/(2+x)$. Fix $b>0$, put $c=b+\pi/|t|$ and choose the *intermediate* energy $a$ by
$$
        b<a<c,\qquad k(a)=\tfrac12(k(b)+k(c)).
 \tag{2}
$$
Pick a large $D>c$. Choose two finite chains
$$
    b=b_0<\cdots<b_m=a,\qquad
    c=c_0<\cdots<c_n=D
$$
whose adjacent $k$-values differ by at most $\rho$. For example divide the two intervals of $k$-values into equal pieces. Around each left endpoint $x$ use a disjoint interval $I_x=[x,x+l)$ with the same positive length $l<1$. We may make $l$ arbitrarily small **after** choosing the chains. Write $v_x$ for a vector with any common profile translated from $[0,l)$ to $I_x$.

Define a unitary $T$ by the following rules on all profiles.
$$
 \begin{array}{ll}
    v_{b_i}\mapsto v_{b_{i+1}} & (i<m),\\
    v_{c_i}\mapsto v_{c_{i+1}} & (i<n),\\
    v_a\mapsto(v_b+v_c)/\sqrt2,\qquad&
    v_D\mapsto(v_b-v_c)/\sqrt2 .
 \end{array}
 \tag{3}
$$
Leave the ground and the rest of the space fixed. On the displayed subspaces the first two rows fill all but the two initial slots isometrically. The last row fills those two slots by an orthogonal matrix. The rival is $R'=(T\otimes T)^* R(T\otimes T)$ with $H'=T^*HT$.

The mechanism is entirely in the last row. The two output energies have the **correct average resolvent** for $a$. Their **phases at time $t$ are opposite**. The orthogonal input completing that change of basis is at a high energy. The chains fill the remaining slots while changing the resolvent by very little.

## 2. Why every restricted calibration can miss it

Denote the union of the intervals by $G$ and put $M=(m+n+2)l$. For a probe $\xi$ of norm at most one and Schmidt rank at most $r$, [the leg estimate](PROBES.md#2-the-part-of-the-comparison-that-tests-entanglement) gives a remainder at most $13\sqrt{r M/(2+b)}$. Consider the remaining form on $z=z_\xi$ with $\|z\|\le\sqrt2$.

Replace $k$ by its value at each left endpoint on these intervals. This costs at most $l/4$ in multiplier norm and at most $l$ in the difference of the two quadratic forms. For the step multiplier $k_0$, put $A=T^* k_0 T-k_0$. Its norm is at most $1/2$ by positivity and $0\le k_0\le I/2$. On compressing away $I_D$ the remaining matrix is diagonal in interval coordinates. Its entry at $I_a$ is zero by (2), and all others are of modulus at most $\rho$. Write $z=z_0+z_D$ for the split at $I_D$. The energy bound gives $\|z_D\|^2\le2F/D^q$, by adding the two leg contributions. Therefore
$$
       |\langle z,A z\rangle|
       \le 2\rho + \tfrac12(\|z\|+\|z_0\|)\|z_D\|
       \le 2\rho+2\sqrt{F/D^q}.
$$
The overall probability discrepancy is at most
$$
       \boxed{\quad 2\rho+2\sqrt{F/D^q}+l+
                  13\sqrt{r M/(2+b)} .\quad}
 \tag{4}
$$
Choose $\rho$ small and $D$ large, then $l$ small to make this arbitrarily small. The order of these choices allows **any finite** $F,r$ at the requested tolerance.

For a uniform Schmidt tail bound, truncate to the first $r$ terms **without** normalizing. The energy in (1) cannot increase. Each reduced operator is a sum of the retained positive Schmidt terms. Cut unbounded observables off first and then take a monotone limit. The discrepancy from the discarded vector is bounded by twice its norm as in [the unrestricted energy calculation](PROBES.md#4-which-other-restrictions-have-the-same-rate). Thus the conclusion applies in particular to any finite entanglement entropy budget. Requiring (1) also in the rival frame only shrinks the calibration class.

## 3. Later predictions can be perfectly distinct

Choose any unit $v_a$. For the two predicted evolutions the inner product on this input is exactly
$$
      \langle U_t v_a,T^* U_t T v_a\rangle
               =\tfrac12(e^{-it(b-a)}+e^{-it(c-a)})=0.
 \tag{5}
$$
The common shape cancels because the changes of variables are translations, so this is exact at **nonzero bandwidth**. The moment budget of this input under both models is at most $(c+1)^p$. For an arbitrary smaller $E>0$ put $w=\min(1,E/(c+1)^p)$ and use $\sqrt{1-w}\,g+\sqrt w\,v_a$. This has both moments within budget. The overlap is $1-w$, so the trace distance is at least
$$
                   \sqrt{2w-w^2}>0
$$
at every calibration tolerance. Even the full spectral support of this input in both frames lies below $c+1$.

One can take $b=1$ and increments in **energy** also at most one by refining the chains. Then $T$ sends every input of finite true energy moment to one of controlled moment, uniformly in the example. To see this, the upward moves are by at most one or directly from $a$ to at most $c+1$. Bound the squared norm of each sum in the two special output slots by the sum of the two input squared norms. Thus $(2+H')^q\le C_{q,t}(2+H)^q$ as forms with a constant independent of tolerance. The reverse inequality fails. The preimage of $v_b$ is $(v_a+v_D)/\sqrt2$. The distinction is important for [the positive result with two-sided comparison](COMPARABLE.md).

## 4. The failure also occurs on finite ladders

Use the finite measurement of [FINITE-CLOCK](FINITE-CLOCK.md) with nominal energy step $h$. Take the same chains and round each endpoint to a distinct positive level $j$ with $|jh-x|\le h$. Use a single basis vector there in place of each interval. Choose $Nh>2(D+1)$ and send $h$ to zero **after** the chains have been chosen. The ground leg multiplier becomes $(2+(j-1)h)^{-1}$, uniformly within $O(h)$ of $k(x)$ at each selected level. Thus the leg proof still works, with $D$ replaced by $D-h$ and a vanishing rounding error.

For clarity, let $L_0=m+n+2$ count the selected levels. At a total $s\le N$ at most $2L_0$ positive splits involve one of them. Their total weight in the sum direction is at most $L_0 h$. At $s>N$ involving a selected level, $s\le N+(D+1)/h$, so $2N+1-s>N/2$. The total weight is at most $4L_0/N$. These bounds replace the small-fiber estimate used in (4). At a selected total the squared coefficient of a positive split is at most $h/2$, hence the squared norm of the restricted interior amplitude is at most $rL_0 h/2$ by discrete Cauchy–Schwarz. The remainder again tends to zero. The two output phases approach opposite signs. One may choose $Nh\to\infty$ so the intrinsic balanced spacing divided by $h$ tends to one. For each fixed chain this also gives the result with that time convention, taking the ceiling large enough before going to the next chain.

[The size calculation](SIZE.md) gives exact finite phases, dimension bounds, Lean checks and numerical examples. This is a sequence of increasing dimensions. No fixed finite dimension with an informationally complete family of probes is claimed to exhibit irreducible ambiguity.

## 5. With all entangled probes the conclusion reverses

Assume now only (1), allowing **arbitrary** Schmidt spectra. For small positive $\epsilon$ the worst prediction error is at most a constant depending on $t,p,E,q,F$ times
$$
 \begin{cases}
      \epsilon^{p/[2(q+2)]}, &0<p<q+2,\\
      \sqrt{\epsilon\log(1/\epsilon)}, &p=q+2,\\
      \sqrt\epsilon,&p>q+2.
 \end{cases}
 \tag{6}
$$
This is an upper estimate. No optimality of (6) is assumed. Its role is to distinguish a limitation of bounded entanglement from one caused by the energy budget alone.

### Gaining control on a finite range

Let $P_s=1_{H\le s}$ and let $Q_s$ cut off **total** energy at $s$ on the pair. Write $D=R'-R$. For any unit $\xi$ in $Q_s$ use it with amplitude $\sqrt\alpha$ and the two-ground vector with amplitude $\sqrt{1-\alpha}$, choosing the relative phase to make the norm one, and then using its opposite. Take $\alpha=\min(1,F/(2s^q))$. Both probes obey (1), since the energy operator kills the ground. Averaging their discrepancies and testing the two-ground vector separately gives
$$
         \|Q_s D Q_s\|\le2\epsilon/\alpha,\qquad
         \|D Q_s\|\le\sqrt{2\epsilon/\alpha}.
 \tag{7}
$$
For the second inequality $Q_s$ commutes with $R$ and $D^2=R+R'-RR'-R'R$. Compressing gives two diagonal blocks of $Q_s D Q_s$ in the yes and no spaces of $R$, with the sign on the yes block reversed. This step needs access to every vector in the range of $Q_s$ after dilution, regardless of entanglement.

The ground line remains close. Test on $g\otimes v_j$ with $v_j$ the orthonormal indicators of disjoint intervals shrinking to energy zero, normalized and chosen to satisfy (1). The true probabilities tend to $1/2$. By [the compact remainder calculation](OPERATOR.md#2-identifying-the-ground-with-a-linear-error-bound) the rival probabilities have limsup at most $|\langle g,Tg\rangle|^2/2$. Thus $d(g,Tg)\le\sqrt{2\epsilon}$. After a scalar phase and rotation of $T$ on the left by at most $2\sqrt\epsilon$ in norm assume $Tg=g$. This adds at most $8\sqrt\epsilon$ in (7)'s second inequality. Write $\delta_s=C_F\sqrt\epsilon(1+s^{q/2})$ for the resulting bound. It gives
$$
             \|[T\otimes T,R]Q_s\|\le\delta_s .
 \tag{8}
$$

### Localizing the recursion without assuming the rival preserves our cutoff

Use the same sum isometry $S$, ground leg $L$, and $A=2+H$ as in [the graph estimate](DYNAMICS.md#3-two-consequences-of-an-almost-invariant-comparison). Put
$$
 G=S^*(T\otimes T)S,\quad U=U_t,\quad Z=TU-UT,\quad C=G U-U G.
$$
It matters that both terms of $Z$ start with a vector specified in the **true** coordinates. Using $S P_s=Q_s S$ and the map $i:v\mapsto g\otimes v$ with $iP_s=Q_s i$,
$$
       \|(T L-L G)P_s\|,\quad\|(L T-G L)P_s\|\ \le\delta_s .
 \tag{9}
$$
The first difference is $i^*(I-R)(T\otimes T)S$ and the second is $S^*(T\otimes T)(I-R)i$. There is no appeal to the inverse transformation preserving the cutoff. Since $U$ commutes with $L,P_s$, the same two inequalities hold for $Z,C$ with error $2\delta_s$. The split identity now reads
$$
          C=S^*(Z\otimes T U+U T\otimes Z)S .
 \tag{10}
$$
Both unused factors are unitary, which is exactly what the estimate on the split form requires.

For the low-energy terms note that (9) gives $\|[T,A^{-1}]P_s\|\le2\delta_s$ by expanding $[T,L^2]$ and using the fixed ground. Write $B=A^{-1}$. As in [the two-sided Duhamel bound](PROBES.md#1-upper-bound-from-identical-inputs),
$$
     \|B Z B P_s\|\le 2|t|\delta_s,\qquad
     \|(Z B-B Z)P_s\|\le4\delta_s .
$$
Indeed differentiate $B U_{t-r}T U_r B$ and use $ZB-BZ=[T,B]U-U[T,B]$. Hence both $\|Z B^2P_s\|$ and $\|B^2 Z P_s\|$ are bounded by $2(1+|t|)\delta_s$. This supplies the low row and column estimates on the band, since $B^{-2}$ below energy four has norm at most 36.

Compress $Z,C$ to $P_s$ on **both** sides. Equations (9)–(10) still hold there with each occurrence of the active operator compressed. This follows from the support of $S P_s$ in $P_s\otimes P_s$. Both compressed operators have norm at most two. The [weighted proof](DYNAMICS.md#4-controlling-all-energies-without-losing-a-logarithm) and [input identity](DYNAMICS.md#5-moving-both-half-powers-to-the-input) apply to this pair. In the latter identity replace $D$ by $Z$, $M L-L G$ by $Z L-L C$ and $F$ by $Z-C$. This proves
$$
             \|P_s Z A^{-1}P_s\|\le C_1(1+|t|)\delta_s .
$$

To bound the part missed by this compression, let $a\ge4$, $s=4a$, $P=P_a$, $Q=I-P_s$. Put $X=\|Q Z A^{-1}P\|$, $Y=\|Q C A^{-1}P\|$. In the two inequalities for $Z,C$ compress to $Q,P$ and multiply on the right by $L^{-1}A^{-1}P$, which has norm at most one. They give
$$
      X\le rY+2\delta_a,\qquad Y\le rX+2\delta_a,\qquad
      r=\sqrt{(2+a)/(2+4a)}\le1/\sqrt3 .
$$
In particular $X\le2\delta_a/(1-r)$. Since $\|T^*Z v\|=\|(U-U'_t)v\|$ for the aligned model, undoing the ground rotation yields
$$
          \|(U'_t-U_t)P_a\|\le
               C_{F,q}(1+|t|)\sqrt\epsilon\,a^{1+q/2}.
 \tag{11}
$$

### From bands to moments

Split the true input into energies up to four and consecutive doubling intervals through a cutoff comparable to $\epsilon^{-1/(q+2)}$. On each band apply (11). The norm of the sum is bounded by Cauchy–Schwarz with the square root of the $p$-moment plus the normalization, times
$$
       C\sqrt\epsilon
         \left(1+\sum_{2^j\ \le\ 2\epsilon^{-1/(q+2)}}2^{j(q+2-p)}\right)^{1/2},
$$
where $j$ starts at two. Above the cutoff the norm cost is at most $C\sqrt E\,\epsilon^{p/[2(q+2)]}$. Evaluating the geometric sum gives (6), including the critical logarithm in this proof. Purification and tensoring with an identity are valid just as in [the channel argument](DYNAMICS.md#6-state-predictions-including-external-references).

## 6. A stronger bound using the distribution of energies

There is additional information in (1) beyond a separate worst-case bound on each band. Let $A_2=2+H\otimes I+I\otimes H$. For any unit vector in the form domain use the dilution argument of (7) with its **own** total $q$-moment in place of $2s^q$. This gives
$$
              |\langle v,Dv\rangle|\le K\epsilon\|A_2^{q/2}v\|^2 .
$$
Here and below $K$ denotes a finite constant depending on $q,F$ and the fixed time, allowed to change between formulas. The identity
$$
     \|Dv\|^2=\langle(I-R)v,D(I-R)v\rangle-\langle Rv,D Rv\rangle
$$
and commutation of $R$ with $A_2$ give $\|D A_2^{-q/2}\|\le K\sqrt\epsilon$. This survives the ground adjustment with a larger constant. In (9) use $S A^{-q/2}=A_2^{-q/2}S$ and the same identity with $i$. Consequently both leg errors with $Z,C$ multiplied on the right by $A^{-q/2}$ have norm at most $K\sqrt\epsilon$.

Put $F_0=Z-C$. On the band $P_s$ apply the anticommutator integral of [the graph argument](DYNAMICS.md#3-two-consequences-of-an-almost-invariant-comparison) to $L F_0+F_0 L$. It gives
$$
    \|P_s A^{-1/2} F_0 A^{-1/2}P_s\|
       \le K\sqrt\epsilon\,(2+s)^{(q-1)_+/2}\log(2+s),\qquad s\ge4 .
 \tag{12}
$$
To check the integral, the left exponential costs at most $\|L e^{-uL}P_s\|$ because $A^{-1/2}\le L$ and both are multipliers. The right exponential with the energy powers costs at most $(2+s)^{(q-1)_+/2}$. Put $l=(2+s)^{-1/2}$. For the left factor use one on $0\le u\le1$, $1/u$ on $1\le u\le1/l$ and $l e^{-ul}$ afterwards. These bounds follow by maximizing $y e^{-uy}$ for $l\le y\le1$.

Use the same weighted proof as before on the upper part of $P_s$, now with $w(x)=x\log x$ for $x>4$ and zero elsewhere. In the split average,
$$
       w(x)-\Psi(w)(x)=\frac{x^2/2+16\log4-8}{2+x}
                \ge \tfrac29(2+x)\qquad(x>4).
$$
When cutting off low rows and columns, we need an estimate for their error **in the weighted form**, not the unweighted bound for the whole band. Here are the details. Write $P=P_4$, $J=I-P$. The commutator estimate $[T,A^{-1}]A^{-q/2}=O(\sqrt\epsilon)$ follows from the two weighted leg errors for $T,G$. The Duhamel argument above then yields
$$
       \|Z P\|\le K\sqrt\epsilon,\qquad
       \|P Z A^{-q/2}\|\le K\sqrt\epsilon .
$$
Hence $\|A^{-1/2}P_s(Z-JZJ)P_s A^{-1/2}\|$ is bounded by the right side of (12), using $Z-JZJ=ZP+PZJ$. The split lift of this removed operator has at most **twice** the same weighted bound on the band. In fact $S^*(A\otimes I)S\le A$ and $S^*(I\otimes A)S\le A$ by the nonnegative splits, and the unused tensor factors have norm one. This supplies the residual bound required in the weighted proof.

The least constant argument of [section 4](DYNAMICS.md#4-controlling-all-energies-without-losing-a-logarithm) now applies with $A$ in place of $\sqrt A$ and $2/9$ in place of $1/6$. It gives the right side of (12) times $K s\log s$ for $\|P_s Z P_s\|$, restoring the low part as above. For the output beyond $4a$ use exactly the two-block estimate after (10). Putting $s=4a$,
$$
   \|(U'_t-U_t)P_a\|\le K\sqrt\epsilon\, a^{d/2}\log^2(2+a),
              \qquad d=\max(2,q+1).
 \tag{13}
$$
Using the same doubling argument up to $\epsilon^{-1/d}$ gives an upper bound of order $\epsilon^{\min(1/2,p/(2d))}$ times at most $(1+\log(1/\epsilon))^{5/2}$. Below $p=d$ one can improve the logarithm. Split instead at $a=\epsilon^{-1/d}(1+\log(1/\epsilon))^{-4/d}$. The sum is dominated by the last band and the bound becomes
$$
            O\!\left(\epsilon^{p/(2d)}
                (1+\log(1/\epsilon))^{2p/d}\right)
                 \quad(0<p<d).
 \tag{14}
$$
For $p>d$ the series converges even with the logarithms and the upper bound is $O(\sqrt\epsilon)$.

## 7. Lower bounds for unrestricted entanglement

Each of the following examples is allowed when calibration energy is limited and Schmidt rank unrestricted.

1. Dilation gives $\Omega(\epsilon^{\min(1,p/2)})$ even without the calibration energy restriction by [the phase calculation](DYNAMICS.md#7-matching-lower-bounds).
2. Exchange the two high intervals at $B$ and $B+\pi/|t|$ from [the rank-limited construction](PROBES.md#3-a-worst-case-pair-with-the-same-ground), now of fixed small width. The difference of projections vanishes on total energy below $B$ and has norm $O(B^{-1/2})$ by [the high-band estimate](OPERATOR.md#changes-in-high-narrow-bands). The squared norm of any allowed probe above this threshold is at most $2^q F/B^q$. Hence the discrepancy is $O(B^{-q-1/2})$. Choose $B$ a sufficiently large constant times $\epsilon^{-1/(q+1/2)}$. The same prediction witness gives $\Omega(\epsilon^{p/(2q+1)})$.
3. Rotate two intervals of the same small width at fixed low energy $b$ and at $B=b+(2j+1)\pi/|t|$ by an angle $\theta=\gamma\sqrt\epsilon$. Let $B$ be of order $\epsilon^{-1/q}$. The difference of projections has norm at most $4\theta$. Its compression to total energies below $B$ is $O(\theta^2)$. To verify the latter, the first derivative at zero is a commutator with the sum of the two skew rotation generators. Each generator takes vectors below this cutoff to zero or into the complement, and $R$ preserves the cutoff. The compressed derivative is zero and the full second derivative has norm at most 16 by two commutator bounds. For a probe satisfying (1), the terms involving the high part cost at most $8|\theta|\sqrt{2^qF/B^q}$. Thus small enough $\gamma>0$ gives an allowed pair. Use a prediction input in the low interval with upper endpoint below $E^{1/p}$. Its pure-state trace distance is $|\sin(2\theta)|$, yielding $\Omega(\sqrt\epsilon)$.

Consequently for $p>d$ the square-root rate is **sharp**. For mean energy in both tasks, $p=q=1$, we now have
$$
     \boxed{\quad
      c\,\epsilon^{1/3}\ \le\ \text{worst trace distance}\
          \le K\,\epsilon^{1/4}(1+\log(1/\epsilon)).
          \quad}
$$
The two powers differ. Identifying the best rate at these physically relevant budgets remains open in this work. The demonstrated distinction is between **possible uniform calibration** and **failure of uniform calibration**. It concerns an idealized class with no minimum feature width, uniform dimension bound or restricted prior on the unknown unitary.

[Energy-constrained discrimination](https://arxiv.org/abs/2006.06659) [C318-2] and [continuous-variable data hiding](https://arxiv.org/abs/2102.01100) [C336-1] motivate separating probe resources from prediction error. Here we are learning an evolution law indirectly from a static projection. The energy used to define admissible calibration probes is itself specified in true coordinates, an extra premise of the performance guarantee. These proofs are model-specific.

