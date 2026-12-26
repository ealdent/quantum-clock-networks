# If the law is local, how many clocks can fit?

[Study 26](README.md) · [Static reconstruction](Detuning.md) · [The sharp measure](Continuum.md)

A reader ambiguity motivated this study. Two readings can select incompatible apparent evolutions from the same state. A new question is whether **every** admissible way of resolving the space between fixed end detectors must agree. In this model the answer is yes on the occupied sector at the optimum, even if the two proposed observables were never assumed to commute with each other.

## 1. The locality assumption

Let $D$ be a self-adjoint operator, $H=D^2$, with the ground space, gap $\sigma^2$ or larger, and two projections $A,B$ of [Detuning](Detuning.md). An admissible coordinate is a bounded observable $0\le X\le I$, $XA=0$, $XB=B$. It preserves $\operatorname{dom} D$, and
$$
\Gamma=[D,X],\qquad \|\Gamma\|\le1,\qquad [\Gamma,X]=0. \tag{1}
$$
The commutator initially defined on the domain must extend to the bounded operator indicated. Its extension is skew-adjoint. Both the norm and the commutation requirement matter. A bounded commutator alone is insufficient for the argument. A length $L$ in this convention amounts to testing $LX$ with the same bound, or equivalently using $LD$ with $X$.

The motivation is a first-order differential law. The ordinary product rule for such a coordinate is
$$
[D,g(X)]=\Gamma g'(X).
$$
It follows from (1) for polynomials, then for $C^1$ functions on the interval by uniformly approximating the derivative by polynomials and integrating. Closedness of $D$ justifies domain preservation in this limit. The postulate does not specify the probability distribution, dimension of the position space, states at intermediate readings or any parameterized sequence of operations. It does specify a notion of locality. Compare [Connes on spectral characterization](https://arxiv.org/abs/0810.2088), [D'Andrea, Lizzi and Martinetti on spectral geometry with a cutoff](https://arxiv.org/abs/1305.2605) and [McIntosh and Morris on propagation for first-order systems](https://arxiv.org/abs/1201.1818).

## 2. A static barrier estimate

Take $G=e^{nX}$, $n\ge0$, and $Y\in\operatorname{dom}D^2$. Then
$$
\operatorname{Re}\langle GY,GD^2Y\rangle
=\|DGY\|^2-n^2\|\Gamma GY\|^2
\ge -n^2\|GY\|^2.
$$
Indeed $GDY=DGY-n\Gamma GY$ while $D G^2Y=G(DGY+n\Gamma GY)$. Use symmetry and take the real part. No application of $D$ to $\Gamma GY$ is needed.

Let $Y=(H+\lambda^2 I)^{-1}u$, $u$ in $A$, with $\lambda>n$. Since $Gu=u$, Cauchy–Schwarz gives
$$
(\lambda^2-n^2)\|GY\|\le\|u\|,\qquad
|\langle Y,v\rangle|\le \frac{e^{-n}\|u\|\|v\|}{\lambda^2-n^2}
$$
for $v$ in $B$. The bound applies to the **full endpoint subspaces**. For $\beta_n=n+\sigma+2$ and $\lambda_n^2=\beta_n^2-\sigma^2$, one has $\lambda_n^2-n^2\ge\beta_n$. This proves the static sample hypothesis.

Replace the right end by the spectral subspace $X\ge x$ and put $G=e^{nX/x}$, $0<x\le1$. Equivalently use $xD$ and the coordinate $X/x$ with commutator norm at most one. The estimate only needs $\|G^{-1}v\|\le e^{-n}\|v\|$ at that end. Apply the same signed support argument to the rescaled operator. For $C_x=\cos(x\sqrt{H-\sigma^2})$, the state $C_x AW$ is supported in $X<x$ for $x>0$. The reflected argument places $C_{1-x}BW$ in $X>x$ for $x<1$. Zero at the boundary follows by continuity of the scalar matrix element from within the separated region.

Therefore (2) of [Detuning](Detuning.md) holds. **If it is attained**, the split proved there forces
$$
\mathbf1_{\{X\le x\}} W=L_x,\qquad 0\le x<1,\qquad
\mathbf1_{\{X<1\}}W=L_1.
$$
In particular there is no extra occupied mass on either plateau. Every admissible coordinate gives exactly these same vectors. Applying the projections to each $L_y$ then gives agreement on their full closed span. The two coordinates need not be jointly measurable on any dark sector. A claimed length larger than the optimal one is impossible since $\cosh(L\sigma)$ strictly increases. No assumption that the distance is achieved in a general system has been used. This is a rigidity theorem **if** a maximizing coordinate exists.


## 3. What the first-order law must do

Here and in the control studies, use a finite-dimensional input $E$ and an isometry $W:E\to\ker D$ onto the complete ground space. Assume $W^\dagger AW=aI$, $W^\dagger BW=bI$, $a,b>0$, $b=(1-a)/(1+a\sinh^2\sigma)$. Write $\mu=a\delta_0+\nu+b\delta_1$, $d\nu=\rho\,dx$ for the forced law. Let
$$
\mathcal U=L^2(\mu;E),\quad \mathcal J=L^2(\nu;E),\qquad
Q:\mathcal U\longrightarrow\mathcal J,\quad Qf=f'.
$$
The domain is $H^1$ with values on the atoms equal to the traces. This version of the derivative uses the weighted space for its output. Multiplication by $\sqrt\rho$ on that space gives the unweighted convention of [Continuum §4](Continuum.md). Thus $Q$ is closed, densely defined and onto. Its adjoint acts on $H^1$ with
$$
(Q^\dagger h)_{\rm int}=-h'-(\rho'/\rho)h,\quad
(Q^\dagger h)(0)=-\rho(0)h(0)/a,\quad
(Q^\dagger h)(1)=\rho(1)h(1)/b.
$$

**Claim.** Two orthogonal isometries $\Phi:\mathcal U\to\mathcal H$, $\Psi:\mathcal J\to\mathcal H$ are forced. Their sum reduces $X,D,\Gamma$. In these coordinates,
$$
Wv=(v,0),\qquad X(f,h)=(xf,xh),\qquad
D=\begin{pmatrix}0&Q^\dagger\\Q&0\end{pmatrix},\qquad
\Gamma(f,h)=(-\iota h, f_{\rm int}). \tag{2}
$$
Here $v$ denotes a constant function and $\iota$ inserts zeros at both atoms. This also gives an example attaining all assumptions, by taking exactly these spaces and operators. The displayed block operator is self-adjoint on $\operatorname{dom}Q\oplus\operatorname{dom}Q^\dagger$ by the adjoint definition and closedness of $Q$. Its nonzero squared spectrum follows from [Continuum](Continuum.md).

**Proof.** First $\Phi(fv)=f(X)Wv$. The unique prefixes and their matrix weights extend this isometrically from simple functions. Its range reduces $D^2$, with restriction $Q^\dagger Q$, by [Detuning §4](Detuning.md). In particular $\|D\Phi f\|=\|Qf\|$ for every form-domain vector.

The commutator kills every point mass of $X$. Fix a point $t$. Choose continuous functions $k_j$ bounded by one, equal to one at $t$, supported in shrinking neighborhoods of $t$. Their primitives $g_j$ from zero converge uniformly to zero. For $u\in\operatorname{dom}D$, $g_j(X)u\to0$ and $Dg_j(X)u\to\Gamma\mathbf1_{\{X=t\}}u$ by the product rule and bounded convergence. Closedness and density prove the assertion. No trace of an interior derivative has to be assigned at an atom.

Now $D\Phi f=\Gamma\Phi\iota f'$ first for continuously differentiable $f$ and then for the form domain by approximation. Put $\Psi h=\Gamma\Phi\iota h$. Every $h$ is a derivative, so the energy identity makes $\Psi$ an isometry. For any continuous scalar $k$ with primitive $g$,
$$
W^\dagger\Gamma k(X) W=W^\dagger[D,g(X)]W=0.
$$
Multiplying tests and using density gives $\Phi^\dagger\Psi=0$. Also $I-\Gamma^\dagger\Gamma\ge0$ has zero quadratic form on $\Phi\iota\mathcal J$. Therefore $\Gamma^2=-I$ there. This proves the claimed commutator action. For $h\in\operatorname{dom}Q^\dagger$ take $Qf=h$. Then $f\in\operatorname{dom}Q^\dagger Q$ and $D\Psi h=D^2\Phi f=\Phi Q^\dagger h$. The block restriction just constructed is already self-adjoint. Applying its resolvents at both signs of $i$ shows that the sector reduces $D$. This proves (2).

## 4. What kind of time is this?

The two components carry more structure than an ordering of labels. The first stores the occupied history and the second carries the response to a gradient. In the interior $i\Gamma$ has both eigenvalues $+1,-1$. The clock in its ground space has **zero conditional current at every reading** since $W^\dagger\Gamma k(X)W=0$ for every bounded position test. The derivative and a unit speed scale have been recovered in the response, yet the state does not select a direction of flux. Interchanging the end detectors and reflecting the coordinate gives the reversed description. If $D$ is a constraint, calling $i\Gamma$ a physical velocity would require an extra interpretation of $D$ as a generator.

The extremal condition has real content. Take a longer interval with a nonmaximal requested separation. Many different smooth nondecreasing functions of the original coordinate with slope bounded by one can give the same two endpoint values. Even on the occupied state the interior readings can then disagree. The spectral optimum removes just this freedom for the specified end detectors and metric.

[Barrier](formal/Barrier.lean) and [Decay](formal/Decay.lean) verify the weighted identities on a possibly unbounded real linear domain and the static bound under the indicated product rule. The real space can be the underlying real Hilbert space of the complex system. The passage through functional calculus, closed operators and completion in this chapter is written mathematics. [Splicing](Splicing.md) tests whether the two components enforce a common law for changing controls.
