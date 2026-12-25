# Every positive classical response table has a static explanation

Suppose someone gives us a table of what the clocks and records show for every combination of switches. We can reproduce **any finite table with no zero probabilities** using one equilibrium device. Each switch has its own independent setting. Adjusting only that switch's local field gives exactly the probabilities predicted from the settings already inside the device. In the binary case even a network in which each spin has at most **three neighbors** suffices. Two neighbors do not suffice in general.

The price can be exponential. The device encodes the desired answer in its parameters. Its hidden variables can depend statistically on the settings. Its construction says nothing about whether agents can exercise choices while the complete physical source stays fixed. That distinction is what makes this a counterexample to a test of agency.

## 1. What is being simulated?

Let $X$ be a tuple of setting registers and $Y$ a tuple of recorded symbols, possibly including a clock. Either tuple may have internal structure. Require a finite table $P(y\mid x)>0$ with every row normalized. Concatenate the registers as $v=(x,y)$ with $n$ coordinates. Write $I_X$ for the set of setting coordinates. Let $d_i$ be the number of symbols on coordinate $i$ and $D_X$ the number of combined settings. Start with

$$
J(x,y)=P(y\mid x)/D_X .
$$

Thus the setting registers are mutually independent and uniform. A Gibbs realization here means a finite positive weight on the registers and hidden variables, with energy equal to minus its logarithm in units where inverse temperature equals one. Pair factors and individual factors give only pair and individual energies. All these variables may also be realized as diagonal quantum observables.

**It suffices to realize the one table $J$.** Multiply the weight by $\prod_{i\in I_X} d_i\pi_i(x_i)$, where each $\pi_i$ is a positive probability law. This alters only individual setting fields. The ratio of the two partition functions is exactly one by summing first on $y$. The new visible law is

$$
P(y\mid x)\prod_{i\in I_X}\pi_i(x_i).
$$

The correspondence holds for all priors with the same interactions. A fixed setting is recovered by conditioning in the original model, or as the limit of priors approaching a point mass. Pinning via an infinite field is outside the finite-field claim. The argument uses no initial record, no rank of the labs, no scheduled transformations and no assumption that an equilibrium can be reached during a history. It compares equilibrium distributions.

Zeros are significant. Finite real energies on all assignments of these registers imply strictly positive probabilities for every visible assignment. For an arbitrary table, mixing every row with a fraction $\epsilon$ of the uniform distribution approximates it within $\epsilon$ in total variation per setting. Zeros can be exact in models that allow forbidden configurations, constrained supports or additional decoding rules.

## 2. One hidden register suffices

For each coordinate let $U_i$ replace the symbol by a uniform one. Use the positive channel $T_i=(1-\epsilon)I+\epsilon U_i$ for $0<\epsilon<1$. Since $U_i^2=U_i$, its inverse is $U_i+(I-U_i)/(1-\epsilon)$. Write $K=\bigotimes_i T_i$. Set

$$
q=K^{-1}J,\qquad W(z,v)=q(z)\prod_i T_i(v_i\mid z_i).
$$

The vector $q$ has mass one because the inverse preserves total mass. It is strictly positive for sufficiently small positive $\epsilon$ by continuity at zero and finiteness of the table. Summing $W$ over $z$ gives $J$ exactly. Here $z$ is **one** central register with one symbol for each possible visible word. Each edge couples it to one register. The channels can have identical noise strength regardless of which leaves are called settings. The central energy $-\log q$ contains the encoded data.

**Saving one coordinate.** Leave a coordinate $j$ of largest alphabet unblurred and invert only on the other coordinates. This gives a positive table $W'(z_{-j},v_j)$. Use its marginal on $z_{-j}$ for the central law and its conditional law of $v_j$ for the last edge. The other leaves use their original noisy channels. This reduces the central alphabet to $\prod_{i\ne j}d_i$ with all factors strictly positive.

A star with $r$ hidden values is a mixture of $r$ product distributions because conditioning on the center separates the leaves. For an arbitrary target law, flatten its tensor into a matrix using any split of the leaves. Each component has matrix rank one, so every such matrix rank is at most $r$. The next test can be much stronger.

## 3. How large must a hidden star be?

For $n$ leaves with a common alphabet of size $d\ge 2$, the **worst-case exact requirement is $d^{n-1}$ hidden values**, even for positive tables with any designated proper subset of coordinates required to be independent uniform settings. This is the classical product-mixture size bound, here applied with the setting condition. The previous section gives the upper bound.

Take the $K=d^{n-1}$ words whose symbol sum is zero modulo $d$. Give those words equal shares of mass $1-\theta$ and all other words equal shares of $\theta$, with $0<\theta<1/(n+1)$. Summing out any one coordinate gives the uniform law on the rest. Every chosen word has more mass than all its one-symbol neighbors combined because $1-\theta>n\theta$. This property is called a strong mode. A mixture can satisfy that strict linear inequality only if at least one component satisfies it. In a product distribution such a word must maximize each individual probability strictly, so each component can supply at most one strong mode. This proves the lower bound. It also holds at any total variation error below $(1-(n+1)\theta)/(2K)$, because the word probability and the probability of its whole neighbor set can each move by at most that error.

**A bound at fixed error for binary data.** Let $E$ and $O$ denote the even and odd words. For a product distribution with probabilities $p_i$ of a one, the difference of their masses is $\prod_i(1-2p_i)$. When this is positive, the most likely word is even and has probability $\prod_i\max(p_i,1-p_i)$, at least the difference. Thus for a mixture $Q$ of $r$ components there is a set $F$ of at most $r$ even words with $Q(E\setminus F)\le Q(O)$. Pick one such word for every component with positive difference. Components with nonpositive difference already satisfy the inequality without removing a word.

Suppose $Q$ is within total variation $\delta$ of the preceding binary example with even mass $1-\theta$, for any $0\le\theta<1/2$. We obtain

$$
(1-\theta)(1-r/K)-\delta\le Q(E\setminus F)\le Q(O)\le\theta+\delta,
\qquad
r\ge 2^{n-1}\frac{1-2\theta-2\delta}{1-\theta}.
$$

This remains exponential at fixed small noise and fixed small error. The bound applies to the joint table. Uniform settings and row errors at most $\delta$ imply the joint error assumption. It counts center values for a single star, with individual coordinates as leaves. Grouping several reports into one leaf changes the bound.

## 4. A network of binary spins with at most three neighbors each

We can also dispense with a single large register. The following proof gives an **exact** finite-energy construction for every strictly positive law $J$ on $n$ visible bits. The graph depends only on $n$. Each visible bit is measured at one designated spin. Degree counts the number of distinct other spins sharing a pair interaction with it, including hidden neighbors. Single-spin fields do not count. No metric layout or fixed upper bound on interaction strengths is assumed.

Put $N=2^n$. Choose a positive scale $c$ so that $2\le b_v=cJ(v)\le M$ for all words, with $M\ge2$. Introduce one binary indicator for each possible word $z$, with field factor $w_z$ for value one and factor one for value zero. When an indicator is one, give it a pair factor $t$ for every coordinate where the visible word disagrees with its address $z$. Every other factor equals one. Eventually $0<t<1$.

To bound the degree, replace each visible bit by a chain of $N$ spins, one per address. Its first spin is the visible register. Replace each indicator by a chain of $n$ spins, one per coordinate. Put its field only on the first spin. For each chain edge give disagreements weight $t$ and agreements weight one. At each address-coordinate pair link the two corresponding chain spins by the preceding test of an active indicator and mismatched visible symbol. Every spin has one cross edge and at most two chain neighbors. There are $2nN$ spins altogether. Each two-bit log factor expands as a constant, two fields and one Ising coupling because $1,s_i,s_j,s_i s_j$ span real functions of two signs.

**Exact solution with finite couplings.** Fix the visible word $v$. The sum over hidden spins is a polynomial

$$
W_v(w,t)=1+w_v+R_v(w,t).
$$

Indeed the terms carrying no factor $t$ have all chains constant, with either no active address or only address $v$ active. All remaining terms carry at least one factor $t$. This separation by powers is a proof device. The physical model will always use $t>0$.

Let $L=2nN-n$ be the number of hidden spins. Each term in the remainder is $t^k$ for $k\ge1$ times a product of at most $N$ distinct field factors. For $w\in[1/2,M]^N$ this gives

$$
0\le R_v(w,t)\le 2^L M^N t,\qquad
\left|R_v(w,t)-R_v(w',t)\right|
\le 2^L N M^{N-1}t\,\|w-w'\|_\infty .
$$

The second estimate follows by changing one factor at a time in each product. Choose a positive $t$ with $2^L N M^N t<1/2$. Then the map with components

$$
F_v(w)= b_v-1-R_v(w,t)
$$

sends the closed box into itself and is a strict contraction in the maximum norm. Its fixed point solves all $W_v=b_v$ simultaneously. For example, iterating from anywhere in the box gives successive differences bounded by a geometric series, so the limit exists and solves the equations by continuity. All field factors and pair factors are strictly positive and finite. Normalization gives exactly $J$. Only the argument for obtaining the parameters uses iteration. No clock, settling dynamics or series of uses of the physical device has been supplied.

The local prior changes of section 1 take place at designated visible spins. They change no edge. The construction uses exponentially many spins, may demand very large energies, and assumes exact real parameters. This is an existence result, with no claim that a generic physical network will reproduce a given table.

**Why degree two fails.** A finite graph with maximum degree two consists of paths, cycles and isolated vertices. Summing over a stretch of hidden spins gives an effective factor on its at most two visible endpoints. Hence the logarithm of the positive visible law is a sum of functions each involving at most two visible bits. On three bits its alternating sum must vanish, or equivalently the products of the four even and four odd probabilities must agree. The noisy parity law in section 3 violates this whenever $\theta\ne1/2$. At $\theta<1/2$ it continues to violate it under any total variation error strictly below $(1-2\theta)/8$, since every even probability is still larger than every odd one. The first two bits can be independent settings and the third a report. Thus three is the smallest degree permitting universal representation in this model.

**Size still matters.** A binary graph with $s$ spins and maximum degree three has at most $s+\lfloor3s/2\rfloor$ free fields and couplings. For $k<n$ setting bits the dimension of the response table is $2^n-2^k$. Exact universal representation requires the first number to be at least the second. To see this, the map from the parameters to the conditional table is smooth. On any bounded parameter box it is Lipschitz, so if the parameter dimension is smaller, a grid of mesh $h$ covers its image by balls of total table volume tending to zero with $h$. Countably many boxes and finitely many graphs and readout assignments at fixed size still cover only a set of volume zero. This concerns exact representation. It gives no error lower bound for an individual small network.

## 5. What this rules out

A positive table, independent settings inside the equilibrium law, agreement between conditioning and replacing local priors, and even a maximum of three neighbors per binary spin are jointly insufficient to establish an internal causal action. In these constructions the hidden distribution generally changes across settings. A full-source independence constraint or an independent physical bound on which hidden states may change would be additional input. Clock labels are simply part of $Y$.

The claim concerns finite classical data. It cannot reproduce arbitrary noncommuting measurements from a specified fixed quantum source under arbitrary restrictions on laboratory access. Nor does it supply the ability to perform a replacement within a single history. Even a fit to every possible setting in the table could be engineered from the entire table first. This is a limitation on inference, with no assertion that the static explanation actually occurred.

## 6. Overlap and verification

- The [earlier stationary construction, §13](../../../../studies/temporal-dimension/Temporal_Dimension.tex) already encodes response laws in a general interaction. The [joint example](../../Joint-test.md) has a smaller explicit star for a particular family and exposes where its ordering comes from. The present construction trades that structure for universality.
- [Montúfar, *Mixture decompositions of exponential families* (2013)](https://www.kybernetika.cz/content/2013/1/23) gives the worst-case product-mixture size. [Montúfar and Morton, Theorem 3.7](https://arxiv.org/pdf/1206.0387) give the strong-mode argument used in section 3. The setting restriction, positive edge construction and fixed-error estimate are spelled out here.
- [Yoshioka, Akagi and Katsura (2019)](https://doi.org/10.1103/PhysRevE.99.032113) give an exact transformation of general Ising interactions into binary pair interactions with auxiliary spins. [De las Cuevas and Cubitt (2016)](https://arxiv.org/abs/1406.5955) study universal simulation including low-energy spectra and a partition-function approximation. Section 4 targets a single exact visible marginal at fixed temperature with an explicit degree bound. No claim of priority is made.
- Run `python3 -B check.py` in this directory. The [standard-library check](check.py) uses fractions for two star realizations, 18 pairs of setting priors and the parity obstruction. It enumerates the 65,536 configurations of a two-visible-bit chain construction and checks the constant and remainder terms at one positive parameter choice. It does not solve the general inverse problem numerically. All general proofs on this page are written arguments.
