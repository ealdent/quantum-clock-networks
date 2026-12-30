# A periodic reading and a conditional state that never returns on a whole loop

A clock can have a reading that returns exactly every $2\pi$ and a natural comparison of its conditional states that fails to return after **any** positive whole number of cycles. The comparison rule matters. The effect below is a unitary holonomy, observable by projections along the path. It is neither an entropy increase nor a count of loops stored in the stationary state.

Take the $d$-layer clock of [HARMONICS](HARMONICS.md#1-statement). One can also use the repeated integer frequencies allowed in [RETURN-CHAIN](RETURN-CHAIN.md). All labels, projections, unitaries and raw states $P_tg$ are periodic. A yes answer has probability $1/2$ and leaves the normalized vector $U_tu_1$, where
$$
           u_j=(y_{j-1}+x_j)/\sqrt2,\quad y_0=g .
$$
The $u_j$ form an orthonormal basis at date zero for the yes space of $P$.

## 1. What is actually measured

Start on the stationary preparation at date $t$. Ask yes successively at $t,t-t/m,\ldots,0$ and finally test the prepared ray. The joint probability is
$$
      \frac14\left|\langle u_1,D(t/m)^m u_1\rangle\right|^2,\quad
              D(q)=P U_q P|_{\operatorname{ran}P}.
$$
There is no state reset between the questions. Conditional on the first yes, the probability of surviving the intermediate projections tends to one. In the limit the final joint probability is $S(t)/4$, with
$$
     S(t)=|\langle u_1,e^{-ith}u_1\rangle|^2,\qquad h=PHP|_{\operatorname{ran} P}.    \tag{1}
$$
Indeed $D(q)=I-iqh+O(q^2)$ in norm, and both $D(q)$ and the comparison exponential are contractions. The error in the product is bounded by $C t^2/m$ for fixed $t$ and large $m$. For a finite bandwidth $M=\|H\|$ the bound $M^2 t^2/m$ follows directly by bounding each exponential remainder by half the squared argument using the spectral theorem. The same estimate works with a sum of squared increments along a refined partition.

This is the projection comparison used in [COMPARISON](COMPARISON.md#4-the-measured-change-including-the-comparison-convention). If we instead identify each reading space by $U_{-t}$, the same initial conditional vector compares to $u_1$ for every date. The difference is operationally meaningful only after choosing a means of comparison. The chain of repeated questions implements one of these choices. On a closed loop it can change the ray in a single space with no convention about bases at the two ends.

## 2. What survives compression

After diagonal changes of phase that fix $u_1$, $h$ is a real tridiagonal Jacobi matrix with entries
$$
      \alpha_j=\tfrac12(\lambda_j n_j-\lambda_{j-1}n_{j-1}),\qquad
      \beta_j=\tfrac12 n_j\sqrt{1-\lambda_j^2},\qquad
         \lambda_0 n_0=0,\quad\beta_d=0.                                           \tag{2}
$$
Here $\alpha_j$ is diagonal and $\beta_j$ joins $j$ to $j+1$. This follows by differentiating the compressed tridiagonal matrix in [RETURN-CHAIN](RETURN-CHAIN.md#3-the-boundary-need-not-initially-be-orthogonal). The imaginary off-diagonal entries of $PHP$ become positive by the phase choices. All interior links are nonzero.

Remarkably, **given the complex endpoint amplitude** of (1) for all small $t$, the chain is recoverable from this compression. Its Taylor series gives the moments $\langle u_1,h^m u_1\rangle$. Orthogonalize $1,X,X^2,\ldots$ in the moment inner product with positive leading coefficients until the next norm vanishes. The resulting polynomials applied to $u_1$ give the successive coordinate vectors by tridiagonality and positivity of the links. Multiplication by $X$ in this basis therefore gives all the entries of $h$. Invert (2) by
$$
         r_j=2\sum_{i=1}^j\alpha_i,\qquad
         n_j=\sqrt{r_j^2+4\beta_j^2},\qquad \lambda_j=r_j/n_j .                       \tag{3}
$$
In particular the energy origin must be the prepared energy in this formula. Recovering the endpoint spectral measure from its moments and obtaining the Jacobi matrix are classical facts. Equation (3) gives the additional inversion for this particular measurement model. Our directly measured probability $S$ generally discards phase. We do not invoke (3) on $S$. [The finite all-yes procedure](RETURN-CHAIN.md) uses independent interference terms to get that missing information.

## 3. How late can the last sign appear?

Compare the same interior chain with terminal sign $+$ and $-$. Put $m_q=(h^q)_{11}$ and $D_*=\prod_{j<d}\beta_j^2$. Use $\Delta$ for the first value minus the second. Then
$$
      \Delta m_q=0\quad(q\le2d-2),\qquad
      \Delta m_{2d-1}=n_d D_*,\qquad \Delta m_{2d}=0 .
$$
A walk starting and ending at one needs $2d-2$ steps to visit $d$ and return. The shortest sign-sensitive walk uses one extra stay at $d$ and contributes the diagonal difference $n_d$. With two extra steps, paths whose extra moves are both links do not see the sign. The two stays must include at least one at $d$. Their difference, divided by $D_*$, is
$$
         \Delta(\alpha_d^2)+2\left(\sum_{j<d}\alpha_j\right)\Delta\alpha_d=0
$$
by (2). Each earlier site occurs twice on the shortest round trip. This accounts for the factor two.

The first different amplitude coefficient is imaginary. On squaring the magnitude the first real difference is
$$
          S_+(t)-S_-(t)=
        \frac{2(-1)^{d+1}\alpha_1 n_d D_*}{(2d-1)!}\,t^{2d}
                   +O(t^{2d+2}) .                                                    \tag{4}
$$
Only the cross term with the common first derivative survives at order $2d$. The remainder is even since both probabilities are even. The coefficient is nonzero since $\lambda_1\ne0$. Thus comparing very nearby readings can be insensitive to a terminal change which alters a macroscopic return. This is a Taylor order in the lag. The degree of a static moment and the number of interventions in an experiment are separate quantities.

## 4. An exactly soluble example

Let $d=2$, $n_2=n$ and $\lambda_1=c$. The level splitting of (2) and survival are
$$
        \Delta_\pm^2=1+n^2/4\mp nc,\qquad
        S_\pm(t)=1-\frac{1-c^2}{\Delta_\pm^2}\sin^2(\Delta_\pm t/2).
$$
Take $n=6$, $c=1/6$. The splittings are $3$ and $\sqrt{11}$. Therefore
$$
             S_+(2\pi l)=1,\qquad S_-(2\pi l)<1
                                   \quad\text{for every integer } l\ge1 .
$$
The negative-sign ray can return arbitrarily close by irrational recurrence. There is no uniform separation at all loop counts. At one loop the survival gap is $35\sin^2(\pi\sqrt{11})/396$, about $0.062$.

These two clocks have identical static moments through degree five and identical ordinary joint distributions through three measurements, by [HARMONICS, section 6](HARMONICS.md#6-why-the-degree-and-the-first-differing-record-length-are-sharp). In both, $P_{2\pi}=P_0$ and $P_{2\pi}g=P_0g$. The finite protocol in [RETURN-CHAIN](RETURN-CHAIN.md) distinguishes them with four yes readings and the final return test. In the fine-step experiment the difference concerns a transport built from *which states the projections retain along the intervening path*. Counting a raw clock cycle does not determine that transport.

## 5. Prior work

The compressed-generator limit is standard [quantum Zeno dynamics](https://arxiv.org/abs/0903.3297). [Burgarth et al.](https://arxiv.org/abs/1305.6433) explicitly connect moving projections with non-Abelian phases. The inverse spectral method is related to [finite Jacobi inverse problems](https://arxiv.org/abs/2505.06143) and [single-end spin-chain identification](https://arxiv.org/abs/0810.2866). The specific questions here are which ordinary or static data can leave the holonomy undetermined, how long a terminal change stays invisible, and which extra return measurements identify it. The existence of Zeno phases itself is established physics.


[Independent matrix checks](verification/return_chain.py) compress the original diagonal Hamiltonian, recover its parameters, compare all endpoint moments and survival coefficients through order $2d$ for both terminal signs in four chains, and compute the finite-step products for the example in section 4. At 16,384 steps the absolute errors in $S(2\pi)$ were $0.00294$ and $0.00176$ for the positive and negative signs. The corresponding limiting survivals are $1$ and about $0.937844$. For the joint return probabilities divide by four.

