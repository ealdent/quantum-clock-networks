# What if a resident can change a connection?

[Study 26](README.md) · [Independent checks](checks/links.py) · [End-to-end Lean statements](formal/Influence.lean) · [Making an edit](Records.md)

The first model asked when local changes of **energy** force a circle of quantum operations. Change the question. Can a resident replace a **coupling** without destroying the stationary solution? What if the choice is completely independent at many places? No clock face, program order, or past and future are given.

Two finite experiments recover a different geometry. In one, a tree is forced. In the other, changes act on a tree even when the actual wiring contains loops. A final test distinguishes one timeline from branches. All of these results concern the family of stationary solutions as the contacts are changed. They leave open how a resident makes a change. [The intervention test](Records.md) treats that distinction separately.

## 1. The experiments

As in [the resonance experiment](Resonance.md), start with a finite Hermitian matrix with a simple zero mode $\psi$, nonzero on every site. Work in coordinates where that mode is $\mathbf1$. Call the aligned matrix $L$ in this note. A physical amplitude is $\psi_v x_v$. The nullspace of $L$ is exactly the constants and $L=L^\dagger$. No positivity or gap lower bound is needed for the exact tests.

A named link $e=(a,b)$ has entry $L_{ab}=-g_e\ne0$ and reverse entry $-\bar g_e$. Its labelling as $(a,b)$ is arbitrary. Setting a phase $z$ multiplies the **reverse** entry by $z$ and the first by $\bar z$. Diagonal terms are held fixed. In physical coordinates apply exactly the same phase factors. A trial checks the existence of a nonzero zero-energy solution. A **flat** trial additionally requires such a solution with the original position probabilities, equivalently $|x_v|=1$ everywhere after normalization. These are statements about the same mode in each trial.

| Access | Measurements | Inference |
|---|---|---|
| All off-diagonal entries, one link per unordered nonzero pair | On each link separately try $+i$ and $-i$. Both must retain a zero mode. No population measurements. | The entire support graph is a tree. |
| A declared subset of $m$ links, arbitrary additional interactions in the bare scalar matrix | Require the two **flat** single-link trials. For each unordered pair choose one as first, put $+i$ there, and try $+i$ and $-i$ on the second. Require both joint trials flat. | The $m$ controls act as the edges of a tree with $m+1$ distinguishable positions. Multiple physical sites can occupy one such position. |

Both phases in a joint trial are present in a single static matrix. The word “first” in this recipe merely fixes which control has sign $+i$. The counts are $2m$ and $m(m+1)$ settings, respectively.

### What the tests buy

Choose **any** site $o$ as a reference after the inference. The following properties hold if the stated tests pass.

1. Orient each controlled edge away from the reference in the recovered tree. There is a unique list $w(v)$ of controlled edges on the way to each $v$, with $w(o)$ empty. The lists may leave some operations incomparable.
2. Replace the scalar payload by any finite quantum system. On each selected link replace $-g_e I$ at $(a,b)$ by $-g_e U_e^\dagger$ and its adjoint at $(b,a)$ by $-g_e U_e$, with independent arbitrary unitary matrices. In the aligned coordinates the tested $g_e$ are real. The **entire** new stationary sector is
   $$
   X_v=U_{e_k}\cdots U_{e_1}u,\qquad w(v)=(e_1,\ldots,e_k).
   $$
   There is exactly one solution for every $X_o=u$. There is no invisible additional solution. Conditional states on the actual positions are unitary images and the probabilities are $|\psi_v|^2$ on every unit input. Tensoring with an untouched reference is allowed.
3. Put a qubit flip on one edge and identity everywhere else. At $o$ choose the input $|0\rangle$. Let $D_e$ be the sites that display $|1\rangle$. If **every two controls have some common affected site**, all the lists are exactly the prefixes of one unique sequence containing every control. Conversely, a single prefix sequence implies these pairwise overlaps. In the all-link case each prefix occurs at exactly one site.

The third property needs a calibrated control and a fixed input for comparisons. A qubit flip has orthogonal outputs, so the common-site test can be made from the marginals of separate trials. None of the two phase tests presupposes preparation of that input. They prove the existence of the update law, without identifying the lists from the pass bits.

[Local experiment](formal/Influence.lean) · [All-link proof](formal/Tree.lean) · [Full product and normalization](formal/Products.lean) · [Timeline criterion](formal/Timeline.lean). The formal definition of the complete link set is the row decomposition below. The scalar starting assumptions are the simple constant kernel and Hermitian law. The conversion from the physical basis is a written change of coordinates.

## 2. One phase-sensitive link gives a partition

Suppress $e$ and put $\delta=\mathbf e_b-\mathbf e_a$, where $\mathbf e_j$ is a coordinate vector. At $z\ne1$ summing the new zero equations gives

$$g x_b=z\bar g x_a,\qquad L x=(z-1)\bar g x_a\,\delta.$$

If $x_a=0$, the second equation forces a constant, hence the zero solution. Normalize $x_a=1$. At either setting write $x=\mathbf1+(z-1)d$. Then $d_a=0$ and $Ld=\bar g\delta$. The pinned solution is unique, so it is identical for both settings. The two endpoint equations give $d_b=1$ and $g=\bar g$.

If the trials are flat, $|1+(i-1)d_v|=|1+(-i-1)d_v|=1$. Subtract the squared equations to obtain $\Im d_v=0$. Either equation now gives $d_v(d_v-1)=0$. Thus each site is on one of two sides of the link. Furthermore, $\mathbf1+(z-1)d$ solves the changed law for **every** unit phase. This zero mode is simple even without flatness, by the pinned uniqueness argument. [Bonds](formal/Bonds.lean) · [PhaseCut](formal/PhaseCut.lean).

## 3. Why pairs suffice with hidden wiring

Take two tested links $e,f$ and write $d_e,d_f$ for their recovered zero-one columns. Turn on $+i$ at $e$ and call its flat solution $v=\mathbf1+(i-1)d_e$. Rephase the new law by $\mathrm{diag}(v)$ to make its bare mode constant again. The two joint tests are now precisely the two single tests at $f$. Consequently $\bar v_{a_f}g_f v_{b_f}$ must be real. Since $g_f$ is nonzero real, $d_e(a_f)=d_e(b_f)$. Interchanging the two drops in $d_e^\dagger Ld_f$ gives $d_f(a_e)=d_f(b_e)$.

Let $t$ be the new zero-one column for $f$ in this rephased law. For all sites $j$,

$$
v_j(t_j-t_{a_e})=v_{a_f}(d_f(j)-d_f(a_e)). \tag{1}
$$

Indeed $v\,t$ and $v_{a_f}(d_f-d_f(a_e)\mathbf1)$ have identical images under the law twisted at $e$. The second vector vanishes at both endpoints of $e$, so it sees no twist there. Their difference is a multiple of $v$, fixed by its value at $a_e$. This proves (1). Products of site columns here are componentwise.

If $d_e(j)\ne d_e(a_f)$ then $v_j/v_{a_f}=\pm i$. Both differences of binary numbers in (1) are real, so both vanish. In short,

$$
\boxed{\quad d_e(j)=d_e(a_f)\quad\text{or}\quad d_f(j)=d_f(a_e).\quad} \tag{2}
$$

This excludes the one corner opposite both named links. [Gauge](formal/Gauge.lean) and [Compatibility](formal/Compatibility.lean) prove this without assuming the changed matrix is positive.

Choose a reference $o$. Reverse any link and complement its column when necessary so the column vanishes at $o$. The relations are unchanged. Write $D_e=\{j:d_e(j)=1\}$. By (2) at $o$, the two starting endpoints cannot each be inside the other set. If $a_f\in D_e$ then $D_f\subsetneq D_e$ by (2) and the two endpoint values. Conversely that inclusion means both endpoints of $f$ are in $D_e$. Otherwise the two sets are disjoint or nested the other way. This property is often called a laminar family.

At each site list the containing sets in decreasing order of inclusion. Such sets form a chain and cannot tie. The tail of a link belongs to exactly its strict ancestors. Its head has exactly one more entry, the link itself. Every nonempty list is equal to the list at the head of its last edge. Thus there are exactly $m+1$ lists, including the empty one. This proves the tree statement even if some untested wiring goes between the sets. [Rooting](formal/Rooted.lean) · [Lists and nesting](formal/Branches.lean).

## 4. Why single probes suffice with complete wiring

Here flatness was never tested. Once every $g_e$ is real, the row sums fix the diagonal and the entire law has the form

$$
Lx=\sum_e g_e\,\delta_e (x_{b_e}-x_{a_e}).
$$

Before taking the real branch the contribution of the two rows is $g_e(x_{a_e}-x_{b_e})$ at $a_e$ and $\bar g_e(x_{b_e}-x_{a_e})$ at $b_e$. The single probes gave $Ld_e=g_e\delta_e$ and $d_e(b_e)-d_e(a_e)=1$. Therefore every $x$ obeys

$$
x=x_o\mathbf1+\sum_e(d_e-d_e(o)\mathbf1)(x_{b_e}-x_{a_e}).
$$

Apply $L$ and compare at $o$ to check the equation. Taking the trace as a linear map on $N$ coordinates gives $N=1+m$. A disconnected support graph would admit separate constants in the kernel. So this connected graph has exactly the number of edges of a tree.

There is also a direct algebraic route that needs no graph theorem. The map taking $x$ to its reference value and all its link differences is injective by the preceding equation and square by the count. It is onto. Select a vector with one unit difference and all others zero. It agrees with the corresponding $d_e$ up to a constant, so each $d_e$ has zero differences on all other links. The functions
$$
d_e(d_e-1),\qquad
(d_e-d_e(a_f))(d_f-d_f(a_e))
$$
have zero differences on every link and vanish somewhere. Both are identically zero. This proves binary values and (2), exactly what the partial experiment needed from its extra data. [Foster](formal/Foster.lean) · [Tree](formal/Tree.lean).

## 5. Why arbitrary quantum replacements now work

Write the bare vector law applied to $X$ as the sum of the changes moved to the right. A link contributes $g_e(U_e^\dagger-I)X_{b_e}$ at $a_e$ and $g_e(U_e-I)X_{a_e}$ at $b_e$. Test this equation against $d_e$. The left side is $g_e(X_{b_e}-X_{a_e})$ by Hermiticity. On the right, only the head of $e$ and the complete links strictly inside $D_e$ contribute. Starting with the smallest sets proves $X_{b_e}=U_e X_{a_e}$, since the two contributions of each already treated inner link cancel. This step would fail if untested interactions changed with the settings.

The right hand side is now exactly $\sum_e (Ld_e)(X_{b_e}-X_{a_e})$. Subtract that expansion before applying $L$ and use its simple scalar kernel on each payload coordinate. Thus $X_v=u+\sum_{e:v\in D_e}(X_{b_e}-X_{a_e})$. The sum telescopes along the list, giving the product. Conversely the product assignment has exactly that telescoping expansion and solves the original equation. [Balance](formal/Balance.lean) and [Products](formal/Products.lean) check both implications. No measurement postulate or sequential construction of a state occurs in the derivation.

The possible lists are closed under prefixes. If every pair of controls has a common affected site, their sets are pairwise nested. A smallest set has a site common to all. Its list supplies the full timeline. If a pair is disjoint no list can include both. The [Lean criterion](formal/Timeline.lean) covers the empty and one-control cases as well.

## 6. Controls that break appealing shortcuts

**A hidden crossing that fools every spectral test.** Name five positions $00,00',10,01,11$. Take unit links from $00$ to $10$ and $01$, each contributing $\delta\delta^\dagger$. Add $Z^\dagger Z$ for
$$
Z=\begin{pmatrix}1&-1&0&0&0\\0&1&-1&-1&1\end{pmatrix}.
$$
The added term leaves both named off-diagonal entries unchanged. The ground solution after phases $z,w$ is proportional to $(1,1,z,w,z+w-1)$. It exists for **every** choice. Each single probe is flat. At $z=i,w=-i$ the joint probe is also flat. At $z=w=i$ the last weight is five times the first. The two sets $\{10,11\},\{01,11\}$ cross. This is a positive ground-state counterexample to using resonance alone with incomplete access.

**A hidden loop that passes.** Use six sites in three pairs. Let $D$ take the three within-pair differences. Add $D^\dagger R D$ to the two unit links $(0,2),(2,4)$, with $R$ having diagonal $(1,2,1)$ and only $R_{13}=\bar R_{31}=0.3i$ off it, using one-based indices on $R$. The extra term couples the first and last pairs. All tests on the named controls pass. The stationary amplitudes are $(u,u,Uu,Uu,VUu,VUu)$ for arbitrary payloads. Grouping equal lists gives a line. The six-site support graph still has cycles.

**A spectral test on a selected rim.** In the [dense model](Wiring.md) take $N=6$ and all $d_i=b=1$. Every one of the six nearest-neighbor links retains a zero mode at either single phase. Some of these modes have zero amplitude at a site, so normalizing at that particular site would miss them. The other nine off-diagonal entries are physical links too. Testing all fifteen rejects the tree hypothesis.

[The numerical checks](checks/links.py) also enumerate all connected labelled graphs through five positions at fixed positive weight samples, repeat the trees with signed weights and compare independently chosen three-level gates against the recovered lists. With five sites the 728 connected graphs give 125 trees, 24 of which are a line viewed from the fixed reference. These counts illustrate the analytic statement.

## 7. What is assumed about an observer?

The support graph refers to named degrees of freedom and couplings. A local basis rotation acting on the payload differently at each site can remove all the inferred gates from a tree. It also changes the meaning of a common apparatus measuring the payload at those sites. Keeping the same apparatus calibration is essential.

There is no preferred $o$ from these tests. In a path with two endpoints, either endpoint gives a timeline, in opposite orders. An interior reference gives two branches. A collection of independent controls can have a common future **relative to an input condition** without the law selecting that condition. A control that alters the Hamiltonian is also a different question from a physical action that stays within a fixed stationary sector.

Magnetic variation of graph spectra and its relation to cycle coordinates have a substantial literature. Compare [Berkolaiko's magnetic nodal theorem](https://arxiv.org/abs/1110.5373) and [Colin de Verdière's proof](https://arxiv.org/abs/1201.1110). The trace step is a version of the effective-resistance identity. The tests here use finite changes, include signed spectra and give explicit hypotheses for continuing to arbitrary noncommuting probes. These comparisons do not establish priority.
