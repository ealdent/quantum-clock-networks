# When low-energy products do suffice

In [the energy-limited calibration problem](BUDGETS.md), assume in addition that the two candidate energy scales agree up to a fixed factor on **all** inputs. Put $A=2+H$ and $A'=2+H'$. For some fixed $C>1$ require
$$
            C^{-1} A^q\le (A')^q\le C A^q
 \tag{1}
$$
as quadratic forms, including equality of form domains. This is a quantitative prior on the competing models. Agreement on their ground vectors alone is insufficient. The additive two matches the comparison's resolvent and allows small changes of the ground.

**Candidate theorem.** Fix $q,F,p,E>0$, $t\ne0$ and $C>1$. Calibration probes must have total $q$-moment at most $F$ in true coordinates. Allow all identical inputs $f\otimes f$ obeying this limit, or all products, or any larger class with [uniform Schmidt tails](PROBES.md#4-which-other-restrictions-have-the-same-rate). Bound the discrepancy on all these probes by $\epsilon$. With a true $p$-moment prediction budget $E$, the worst trace distance between the two predicted channels is
$$
       \boxed{\qquad
            \Theta_{q,F,p,E,t,C}
               \big(\epsilon^{\min(1/2,\,p/[2(q+2)])}\big).
              \qquad}
 \tag{2}
$$
At mean energy for both tasks the exponent is $1/6$. Increasing the prediction moment beyond $q+2$ does not beat the square-root rate. The two lower examples give distinct reasons for the two powers. The proof is written. It concerns the stated comparison model, not general Hamiltonian learning.

## 1. Obtaining a weighted resolvent estimate

Write $Y=A^{q/2}$, $Y'=(A')^{q/2}$ and $D=R'-R$. Constants denoted by $K$ can change from line to line, and depend only on the fixed parameters. For form-domain vectors $f,k$,
$$
      |\langle f\otimes k,D(f\otimes k)\rangle|
             \le K\epsilon\|Yf\|^2\|Yk\|^2 .
 \tag{3}
$$
To prove this even with identical inputs only, first normalize $\|Yf\|=1$, so $\|f\|\le1$. Let $u=\min(1/2,\sqrt{F/8})$. The normalized vector proportional to $g+s\omega f$ has $q$-moment at most $4s^2$ when $0\le s\le u$ and $|\omega|=1$, since the denominator in the norm is at least $1/2$ and $H^{q/2}g=0$. Average $Q(g+s\omega f)$ over the three cube roots of unity, with $Q$ as in [the polarization formula](PROBES.md#1-upper-bound-from-identical-inputs). This is a quadratic polynomial in $s^2$ with leading coefficient $Q(f)$. Its values at $0,u/2,u$ are bounded by $(3/2)^4\epsilon$. Interpolation gives $|Q(f)|\le K_F\epsilon$. Restore homogeneity and apply polarization again, now after scaling **each** vector to weighted norm one. This proves (3).

Let $g'=Vg$ and $B=A^{-1},B'=(A')^{-1}$. We claim
$$
        \|Y^{-1}(B'-B)Y^{-1}\|\le K\epsilon .
 \tag{4}
$$
There is a small issue here. Knowing only $d(g,g')=O(\sqrt\epsilon)$ would be too weak. For fixed $f$, use (3) with normalized indicators $k_j$ on disjoint intervals shrinking to zero. Their weighted norms are bounded. By the [compact remainder calculation](OPERATOR.md#2-identifying-the-ground-with-a-linear-error-bound) the limiting true probability is $|\langle g,f\rangle|^2/2$, whereas the rival limsup is at most $|\langle g',f\rangle|^2/2$. Consequently
$$
          Y^{-1}(P_g-P_{g'})Y^{-1}\le K\epsilon I.
$$
The left side has at most one positive and at most one negative eigenvalue, and nonnegative trace since $\|Y^{-1}g\|=\|Y^{-1}\|$. Its **norm** is at most $K\epsilon$. Testing at $g$ gives $d(g,g')^2\le K\epsilon$. Apply the same operator to $g$ and choose the phase of $g'$ so $\langle g,g'\rangle\ge0$. Since $1-|\langle g,g'\rangle|\le d^2$,
$$
               \|Y^{-1}(g'-g)\|\le K\epsilon .
 \tag{5}
$$

In (3) take $f=g'$, whose weighted norm is bounded by (1). For the difference between $K_R(g')$ and $K_R(g)$, expand in $e=g'-g$. The term quadratic in $e$ costs at most $\|e\|^2\|k\|^2\le K\epsilon\|k\|^2$. The cross term is controlled by total-energy conservation,
$$
  |\langle e\otimes k,R(g\otimes k)\rangle|
      \le \|Y^{-1}e\|\|k\|\|(Y\otimes I)R(g\otimes k)\|
      \le \|Y^{-1}e\|\|k\|\|Yk\| .
$$
Indeed $Y\otimes I$ on the yes vector costs no more in norm than $(2+H\otimes I+I\otimes H)^{q/2}$, which commutes with $R$ and on the initial ground leg has exactly the stated norm. Use spectral truncation if needed. This proves (4) after subtracting the half ground projections from the two slices.

By (1), $\|Y(Y')^{-1}\|\le\sqrt C$ and the reversed expression is bounded too. Taking adjoints and using (4) gives
$$
               \|(Y')^{-1}(B'-B)Y^{-1}\|\le K\epsilon.
 \tag{6}
$$

## 2. Separating comparable and distant output energies

Let $P_s=1_{A\le s}$ and $P'_r=1_{A'\le r}$, where $r,s\ge2$. Henceforth write $Z=U'_t-U_t$. From (6),
$$
      \|P'_r(B'-B)P_s\|\le K\epsilon (rs)^{q/2}.
$$
The [two-sided Duhamel formula](PROBES.md#1-upper-bound-from-identical-inputs) works on these two different cutoffs, since each unitary commutes with its own cutoff. Inverting the resolvents on the cutoffs gives
$$
           \|P'_{2s} Z P_s\|\le K |t|\epsilon s^{q+2}.
 \tag{7}
$$

Between $2s$ and $r>2s$ let $Q=P'_r-P'_{2s}$. There is now a resolvent gap. In fact
$$
      \|QP_s\|/s\le\|Q B P_s\|
        \le K\epsilon(rs)^{q/2}+\|QP_s\|/(2s).
$$
Thus $\|Q Z P_s\|\le2\|Q P_s\|\le4Ks\epsilon (rs)^{q/2}$. Above $r$, (1) gives
$$
       \|(I-P'_r) Z P_s\|\le 2\sqrt C(s/r)^{q/2}.
$$
Balance the two terms by $r^q=1/(\epsilon s)$. If $r\le2s$ the trivial bound two is already at most a fixed constant times $\sqrt\epsilon\,s^{(q+1)/2}$. We conclude
$$
           \|Z P_s\|\le K
             \left(|t|\epsilon s^{q+2}
                       +\sqrt\epsilon\,s^{(q+1)/2}\right).
 \tag{8}
$$

Split at $s_*=\epsilon^{-1/(q+2)}$ and use doubling intervals below it. Purification and Cauchy–Schwarz with the moment budget, as in [the band argument](BUDGETS.md#5-with-all-entangled-probes-the-conclusion-reverses), bound the squared prediction error by a fixed multiple of
$$
      s_*^{-p}
        +\epsilon^2\sum_{2^j\le 2s_*}2^{j(2q+4-p)}
        +\epsilon\sum_{2^j\le 2s_*}2^{j(q+1-p)}
$$
with $j\ge1$. If $p\le q+2$ this is $O(\epsilon^{p/(q+2)})$ (the possible logarithm at $p=q+1$ is absorbed by the strictly smaller exponent). For $p>q+2$ the bound at $p=q+2$ suffices. This proves the upper bound of (2).

## 3. Two different sharp obstructions

First take the exchange of narrow intervals at $B$ and $B+\pi/|t|$ in [the product-only example](PROBES.md#3-a-worst-case-pair-with-the-same-ground). Condition (1) holds for any $C>1$ eventually. The leg vector in these intervals now has squared norm at most $2F/B^q$ by the calibration budget. The leg discrepancy is $O(F/(|t|B^{q+2}))$. Take $B$ a sufficiently large constant times $\epsilon^{-1/(q+2)}$. Choose a sufficiently narrow interval for the remainder in that note's equation (4), using unnormalized Schmidt truncation as in [the failure construction](BUDGETS.md#2-why-every-restricted-calibration-can-miss-it). The prediction witness gives error at least a fixed multiple of $\epsilon^{p/[2(q+2)]}$.

For the square-root obstruction choose a fixed interval starting at some $b>0$ with $(b+l)^p<E$ for small enough width $l>0$. Pair it by translation with an interval starting at $B$, where
$$
               B-b=(2j+1)\pi/|t|,\qquad B\asymp\epsilon^{-1/q}.
$$
Such a $j$ exists at small $\epsilon$. Mix the two interval spaces by a rotation of angle $\theta=\gamma\sqrt\epsilon$ and leave all other directions fixed. Choose $\gamma>0$ small but fixed. On each pair this rotation, conjugated by $Y$ and $Y^{-1}$, differs from the identity in norm by at most $K_q\gamma$ when the multiplicative range for $B$ has been fixed. The same holds for its inverse. Taking $1+K_q\gamma\le\sqrt C$ proves (1).

The change of the leg multiplier has diagonal entries of modulus at most $\theta^2/2$ and off-diagonal entries at most $|\theta|/2$. The high leg has norm at most $\sqrt{2F/B^q}$. Thus the leg discrepancy is at most $\theta^2+2|\theta|\sqrt{F/B^q}$, which is at most $\epsilon/3$ for sufficiently small $\gamma$. Take the intervals narrow enough for the interior bound and the Schmidt tail as before. For any unit later input in the **lower** interval, the two phases on a translated pair are opposite. The overlap of predicted states has modulus $|\cos(2\theta)|$, so the trace distance is $|\sin(2\theta)|=\Theta(\sqrt\epsilon)$. This example uses a true prediction budget. It need not meet an arbitrarily high moment bound measured with the rival Hamiltonian.

Both examples use a common ground. The growth of energy norms and the input restrictions have independent roles in this problem. The first inequality in (1) rules out the distant completion in [the counterexample](BUDGETS.md#3-later-predictions-can-be-perfectly-distinct). The other controls the cost of unobserved high-energy components in (8). Equation (2) gives a sufficient guarantee with sharp worst cases under the two inequalities. It does not classify all priors that might restore predictability.

The metrics used here are related to [van Luijk's energy-limited transformations](https://arxiv.org/abs/2405.10259) [C318-1]. The two-sided prior and the derivation of (6) from product test statistics are specific to the inverse problem considered here.

