# A single recorded pattern identifies an unknown chain of levels

A binary measurement on a stationary preparation can reach a long chain of otherwise invisible energies. There is a useful alternative to reconstructing it from [static moments](HARMONICS.md). Add the final test of the prepared ray from [RETURN-TEST](RETURN-TEST.md), and record **only whether all the answers, including the last one, were yes**.

## 1. Result

Take the harmonic chain in [HARMONICS, section 1](HARMONICS.md#1-statement), with $d\ge2$ layers, in the units $n_1=1$. In fact we only need $n_j$ to be positive integers, with repetitions allowed. For $j<d$ use $|\lambda_j|<1$, with $\lambda_1\ne0$, and $\lambda_d=\pm1$. The reachable dimension is $2d$. Let $U_t=e^{-itH}$, $U_tg=g$, $P=(I+R)/2$, $P_t=U_t P U_{-t}$. An experiment of length $m$ before the return test supplies
$$
            A(t_1,\ldots,t_m)=|\langle g,P_{t_m}\cdots P_{t_1}g\rangle|^2 .
$$
This is a joint probability per fresh preparation, with no division by a rare branch. Allow any ordered list of calibrated settings. In particular a backwards step in a list means a change of setting.

**Theorem.** At most $7d-1$ exact values of $A$, with $m\le2d$, determine the entire reachable stationary orbit up to a unitary or simultaneous complex conjugation. The competing system may have arbitrary spectrum, dimension, multiplicities and rank. It need not be a chain or have the preparation at a simple energy. It must obey the same pure stationary and projective measurement model with the trusted final ray test.

The choice of experiments can be made one layer at a time from previously determined parameters, with no advance knowledge of $d$. For certification of a specified chain the whole list can instead be fixed at the start. The first layer uses six values. Each following layer uses one test of a norm and two tests at each of three lags. The procedure determines when it reaches a terminal layer. The bound counts distinct probabilities, not individual trials.

**Depth $2d$ is necessary for this single pattern**, even with all possible settings available. Also the worst-case number of exact probabilities to reconstruct an *unknown* $d$-layer chain is of order $d$, even if one can choose each new tuple after learning the preceding probabilities. These are distinct lower bounds. There are lengths shorter than $2d$ at which other answer patterns can already differ, including [ordinary first and last answers](HARMONICS.md#6-why-the-degree-and-the-first-differing-record-length-are-sharp).

The return detector and the time scale in the finite construction are external resources. Section 6 gives a version starting from an unlabelled orbit. There is no assertion of uniform noise stability for finitely many settings and unbounded frequencies.

## 2. Six probabilities for the first layer

Fix $\tau/\pi$ irrational, for instance $\tau=\pi/\sqrt{17}$. Use $A(0)$ and $A(0,t)$ at
$$
                        \pi,\quad \tau,\quad \tau+\pi,\quad 2\tau,\quad 2\tau+\pi .
$$
The first probability is $1/4$, hence $\langle g,Pg\rangle=1/2$. Put $x_1=Rg$, perpendicular to $g$, and $f(t)=\langle x_1,U_t x_1\rangle$. Directly
$$
         16 A(0,t)=|1+f(t)|^2 .
$$
In the reference $A(0,\pi)=0$. Thus $f(\pi)=-1$, forcing $U_\pi x_1=-x_1$ by equality of unit vectors. Its spectrum lies in the odd integers, and $f(t+\pi)=-f(t)$. Subtracting two measurements gives
$$
              \operatorname{Re} f(t)=4[A(0,t)-A(0,t+\pi)] .
$$
At $\tau,2\tau$ this is $\cos\tau,\cos(2\tau)$. Hence the spectral expectation of $(\cos(\tau H)-\cos\tau)^2$ on $x_1$ is zero, by the double-angle formula. Irrationality leaves just the integers $1,-1$. Now $f(t)=\cos t-i\lambda_1\sin t$. The modulus measurement at $\tau$ fixes $|\lambda_1|$. Choose $\lambda_1>0$ by allowing simultaneous complex conjugation, which changes all energy signs. Every probability is unchanged.

In each interior layer, the two normalized spectral components of $x_i$ give the vectors of [HARMONICS](HARMONICS.md#1-statement). Its perpendicular vector $y_i$ is fixed by that convention. In the ordered basis $(x_i,y_i)$ the translation matrix is
$$
   \begin{pmatrix} f_i(t)&s_i(t)\\-s_i(t)&\overline{f_i(t)}\end{pmatrix},
  \quad f_i(t)=\cos(n_it)-i\lambda_i\sin(n_it),\quad
          s_i(t)=\sqrt{1-\lambda_i^2}\sin(n_i t).
$$
Put $y_0=g$. For known swaps $R y_{i-1}=x_i$ the known yes vectors are $u_i=(y_{i-1}+x_i)/\sqrt2$. In particular $Pg=u_1/\sqrt2$.

## 3. The boundary need not initially be orthogonal

Let layers through $j-1$ be known, all interior. For the next unknown vector $x_j=R y_{j-1}$ one must first exclude a component back along $y_{j-1}$. It is already orthogonal to the earlier known swap pairs by unitarity. Write
$$
            D(t)=P U_t P\big|_{\operatorname{ran}P},\qquad
                 z=P y_{j-1},\qquad p=\|z\|^2 .
$$
Between the first $j-1$ known yes vectors, $D(t)$ has a known tridiagonal matrix. The diagonal is $(\overline{f_{i-1}(t)}+f_i(t))/2$ with $f_0=1$, the upper entry is $s_i(t)/2$ and the lower entry is $-s_i(t)/2$. Outside these vectors the only contribution from their span is from the last one, along $-s_{j-1}(t)z/\sqrt2$. Indeed the previous invariant layers are exhausted and $z$ is perpendicular to the known yes vectors. This statement holds for $p=0$ as well.

Use the notation $[q^l,t,q^l]$ for **increments** with $l$ copies of $q$, one $t$, then $l$ copies of $q$, starting from date zero. We take increments in the product from left to right by writing the conjugate amplitude, which has the same magnitude. Thus the measured result for $l=j-1$ is
$$
          4 A[q^l,t,q^l]=|\langle u_1,D(q)^l D(t)D(q)^l u_1\rangle|^2 .             \tag{1}
$$
The left and right factors of $D(q)^l$ are the same, not adjoints of one another. They can reach the boundary only via the unique shortest path. Define
$$
                          b(q)=\prod_{i=1}^{j-1}s_i(q)/2^{j-1},
$$
where the power of two divides the whole product. The column at that boundary is $(-1)^l\sqrt2\,b(q) z$ and the row is $\sqrt2\,b(q) z^*$. The other components are known from the tridiagonal matrix. At $t=0$ the middle operator is the identity, so the complex number inside the modulus is
$$
                          K_0(q)+(-1)^l\,2 b(q)^2 p ,
$$
where $K_0$ is known and $K_0(0)=1$. Choose a sufficiently small positive $q$ with $b(q)\ne0$. On $0\le p\le1$ the squared magnitude is strictly monotone, since the real part stays positive and the coefficient of $p$ is real and nonzero. This uses just one value of $A$ with $2j-1$ readings, as a repeated yes at the same setting can be merged.

The reference gives $p=1/2$. Because $2p-1=\langle y_{j-1},R y_{j-1}\rangle$, this forces $x_j\perp y_{j-1}$. Consequently $x_j$ is orthogonal to the entire known invariant prefix, and the same is true of every translate of $x_j$. Repetition of a frequency from an earlier layer causes no ambiguity. We have justified the new yes vector $u_j=\sqrt2 z$ **in the rival**.

## 4. Two real readings of one complex number

The section above fixes every entry of $D(t)$ on the first $j$ yes coordinates except the term $\tfrac12 f_j(t)$ in the last diagonal, where $f_j(t)=\langle x_j,U_t x_j\rangle$ is still arbitrary. One use of $D(t)$ between the row and column in (1) therefore gives
$$
       4 A[q^l,t,q^l]=|K(q,t)+B(q) f_j(t)|^2,\qquad
                   B(q)=(-1)^l b(q)^2/2 .                                         \tag{2}
$$
Here $K$ is the known product with that one unknown term set to zero, retaining $\bar f_{j-1}(t)/2$. For each fixed $t$ other than an odd multiple of $\pi$, use two choices $q,2q$ with $q>0$ small enough. **Their values uniquely determine $f_j(t)$ in the closed unit disk.**

To prove it, put $C=(1+f_1(t))/2$. Tridiagonal multiplication gives
$$
  K(0,t)=C,\qquad
  \partial_q K(0,t)=l\left[-i\lambda_1 C-\tfrac12(1-\lambda_1^2)\sin t\right],
  \qquad
  \operatorname{Im}(\bar C\,\partial_q K(0,t))
                =-\frac{l\lambda_1}{2}(1+\cos t).                                 \tag{3}
$$
Only the first diagonal and the link between the first two sites enter the derivative, including when $j=2$. The unknown term in (2) starts at order $2l$. The last expression in (3) is nonzero.

Represent $K$ by the real row $(\operatorname{Re}K,\operatorname{Im}K)$. The matrix $M$ with rows at $q,2q$ has determinant $q\operatorname{Im}(\bar C\,\partial_q K(0,t))+O(q^2)$ and inverse norm $O(1/q)$. If two values $u,v$ give both squared magnitudes, subtract and divide each row by its own nonzero $B$. Then
$$
              2 M(u-v)=-\binom{B(q)}{B(2q)}(|u|^2-|v|^2).
$$
Since $||u|^2-|v|^2|\le2|u-v|$ on this disk, uniqueness follows once
$$
                \left\|M^{-1}\binom{B(q)}{B(2q)}\right\|<1 .                         \tag{4}
$$
The left side is $O(q^{2l-1})$. This provides a test using only previously known parameters to choose the two increments. It also gives a reconstruction by a contraction on the disk after projecting the fixed-point iteration to the disk. One can instead intersect two circles and keep the unique solution of modulus at most one. The small coefficient $B$ makes accurate implementation difficult in deep chains.


## 5. Closing each layer and both lower bounds

Recover $f_j$ at $t=2\pi,\tau,2\tau$ using (2). None is an odd multiple of $\pi$. The first value is one, which confines the spectrum of $x_j$ to integers. Use $c=\operatorname{Re} f_j(\tau)$ and the observed identity $\operatorname{Re} f_j(2\tau)=2c^2-1$. The spectral expectation of $(\cos(\tau H)-c)^2$ is zero. Thus the absolute integer energy is unique by irrationality. For a member of this family enumerate integers starting at one until $\cos(n_j\tau)=c$. This is a mathematical reconstruction from exact real data. For testing a specified model, equality to its value suffices. Since $\sin(n_j\tau)\ne0$, the imaginary part gives
$$
                    \lambda_j=-\operatorname{Im} f_j(\tau)/\sin(n_j\tau).
$$
If $|\lambda_j|<1$, the two spectral components give the next interior layer. If $|\lambda_j|=1$, the span so far is invariant under $H$ and $R$. Every learned vector is generated by the stationary orbit since the two spectral components can be separated by translations and $x_j=R y_{j-1}$. Thus the reachable span is exactly this one. Any orthogonal, inaccessible part remains entirely unconstrained. Six plus seven times $d-1$ proves the count.

**Depth.** Reverse just the terminal sign. The matrices $D(t)$ on the $d$ yes vectors differ only in the final diagonal. An endpoint-to-endpoint word must use $d-1$ links on the way out, one diagonal factor at the last site, then $d-1$ links back to see the difference. Thus all words with fewer than $2d-1$ factors, i.e. fewer than $2d$ yes readings, have identical complex endpoint amplitudes. The recovery at depth $2d$ distinguishes the signs. The sign of the first imbalance is already fixed by convention.

**Number of probabilities.** Fix the integers and terminal sign, and vary the $d-1$ interior parameters on an open box with $\lambda_1>0$. The theorem just proved separates all points. Every individual experiment is real analytic in the box. If its probability is constant on a connected open patch it removes no parameter there. Otherwise, take a point with nonzero differential and restrict to a small regular level patch, losing just one dimension. The same argument applies to a connected analytic submanifold patch at the next step. An adaptive choice is fixed on this patch because the previous values have been fixed. Iteration leaves a positive-dimensional set of indistinguishable parameters after fewer than $d-1$ probabilities on some branch. The argument is for reconstructing an unknown member with exact scalar probabilities, without side information about its continuously varying parameters. It does not give the same lower bound for rejecting alternatives to a specified point.

## 6. When dates are also missing

Suppose the complete unlabelled set of questions and the $A$ tables are supplied, including pairs. Require any rival to realize that set as the full strongly continuous orbit of the binary projection with the tested preparation. The reference pair function satisfies
$$
      16 A(0,t)=(1+\cos t)^2+\lambda_1^2\sin^2 t.
$$
It is strictly increasing in $\cos t$ since $0<|\lambda_1|<1$. The circle coordinate is fixed up to shift and reflection. For example, relative to a chosen label and its unique antipode, the pair function defines the same angular distance ordering, and its numerical scale can be recovered by the following argument. In the reference coordinate every permutation preserving the function preserves the exact cosine of differences and thus is a circle isometry. A competing one-parameter group acts by these permutations by stationarity. The orbit maps in this coordinate are continuous, since the pair values against two reference points separated by $\pi/2$ determine the sine and cosine continuously. The group is connected and acts transitively, hence consists of all rotations at a fixed nonzero rate.

For an intrinsic construction take the identity component of the group preserving the pair data. Relative to a chosen identity label this is a circle acting freely and transitively. A continuous group isomorphism to the standard circle is unique up to reflection. This uses the topology from the pair data, for example via the embedding by all pair values. It uses the promise that these data come from the stated family. The rate and origin are conventions. In those units the preceding identification applies, with the additional common reflection of the date coordinate possible. The **complete** pair table here is an extra input. The $7d-1$ count was for calibrated dates.

## 7. Relation to previous work

Reconstruction of a chain from one end is an established inverse problem. [Burgarth, Maruyama and Nori](https://arxiv.org/abs/0810.2866) recover couplings with restricted access. [Zhang and Sarovar](https://arxiv.org/abs/1401.5780) study identification of Hamiltonian parameters from time traces. The mathematical use of known interference terms to retrieve phases is also established, for instance in [affine phase retrieval](https://arxiv.org/abs/1608.06117) and [one-dimensional interference measurements](https://arxiv.org/abs/1604.04489). A bounded disk is important to the two-value argument here. Two distances generally leave a reflection ambiguity on the full plane.

The claim investigated here is that one **joint return pattern** with the displayed depth and number of probabilities determines both the binary observable and the translating group on the reached space, even against systems outside this family. The lower bound for unlabelled data also holds since the opposite terminal sign preserves every shorter tuple in the same coordinates. [Transport around a loop](TRANSPORT.md) describes the corresponding physical consequence for a specified comparison of conditional states.


[The high-precision reconstruction](verification/return_chain.py) forms the joint probabilities by projecting the full state and solves (2) in the smaller tridiagonal coordinates. At 110 decimal digits it recovers chains with two, four, five and seven layers using 13, 27, 34 and 48 probabilities, including repetitions such as $1,1,2,2,5,1,7$. It also checks the boundary step with five distinct overlaps, including zero and one. Such precision in a calculation makes no claim about attainable experimental accuracy.

