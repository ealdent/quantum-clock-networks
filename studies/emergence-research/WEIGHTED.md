# When is a time unit part of the comparison?

This variant of the [two-copy construction](COMPARISON.md) separates the information fixing the direction of the translation group from the information fixing its scale. It also gives examples with **no accepted nonstationary product ray**. The readings are recovered by inspecting another part of the same yes subspace.

## A projection with a unique product ray

Let $\mathcal H=\mathbb Cg\oplus K$ with $K=L^2(0,\infty)$, $\|g\|=1$. Let $D$ multiply by a measurable real function satisfying $0<m\le D(s)\le M<\infty$. Consider the orthogonal projection with range
$$
 \mathbb C(g\otimes g)\ \oplus\
 \{J f+V D f:f\in K\},\quad
 J f=(g\otimes f+f\otimes g)/\sqrt2,\qquad
 Vf(x,y)=\frac{f(x+y)}{\sqrt{x+y}} .
 \tag{1}
$$
Both maps are isometries with orthogonal ranges, so the displayed graph is closed. This is a single projection, specified in coordinates to exhibit the example. Given it, one can recover $[g]$ as the only ray whose tensor square passes.

Indeed for $ag+f$ to pass one needs
$$
 f\otimes f=\sqrt2\, a\, V D f.
$$
If $f\ne0$ the sum-kernel theorem gives $f(x)=A e^{-zx}$ with $A\ne0$. Substitution yields $A\sqrt{s}=\sqrt2\, a D(s)$ a.e., impossible by boundedness. [Lean proof](ModularTime/Ground.lean). In [the main example](COMPARISON.md) the corresponding graph weight is $\sqrt{s/2}$, unbounded. It admits a rich family of exact product solutions.

Fix a unit representative $g$. The component of the yes space perpendicular to $g\otimes g$ is the graph of an operator $B$ from the identified $J$ leg to $K\otimes K$. Read off $D=(B^*B)^{1/2}$, $V=BD^{-1}$, both recovered from the input. Multiplying $g$ by a phase multiplies the recovered $V$ by that phase and does not alter $D$.

## Readings and the scale

Take all unit vectors $f\in K$ for which $f\otimes f\in\operatorname{ran}V$. Set the phase by requiring $\langle f,V^*(f\otimes f)\rangle$ positive real. Rephasing $g$ now rephases these representatives by precisely the same amount. In our coordinates these vectors are exactly
$$
 w_{a,t}(x)=a\exp[-(a^2/2+it)x],\qquad a>0,\quad t\in\mathbb R .
 \tag{2}
$$
In fact for $f=A e^{-zx}$ the inverse image of $f\otimes f$ is $A\sqrt{s} f(s)$. Its inner product with $f$ has phase $A/|A|$, and normalization gives $|A|^2=2\operatorname{Re} z$. This is formalized in [Damped](ModularTime/Damped.lean), [Legs](ModularTime/Legs.lean), [Rays](ModularTime/Rays.lean), [AllRays](ModularTime/AllRays.lean).

The reciprocal inner product is
$$
 \langle w_{a,t},w_{b,u}\rangle^{-1}
 = \frac{a^2+b^2}{2ab} + i\frac{u-t}{ab}.
 \tag{3}
$$
Two readings have the same width precisely when the real part is one. Within such a line the imaginary parts add, and every signed real number occurs uniquely as an interval from a fixed reading. [RayCoordinates](ModularTime/RayCoordinates.lean) and [ReadingLine](ModularTime/ReadingLine.lean) verify this without assuming any time labelling in the definition of a reading.

Any map preserving (3) sends $(a,t)$ to $(ba,b^2 t+c)$ with a common $b>0,c\in\mathbb R$. Compare with $(1,0)$ and $(1,1)$ and subtract their imaginary-part equations to find the new width. Either equation then fixes the time. [Lean proof for all such embeddings](ModularTime/ComparisonGroup.lean). These maps act by $f(x)\mapsto b e^{-icx}f(b^2x)$ on the half-line, and the span of (2) is dense by Fourier uniqueness. With $g$ fixed as a vector these transformations intertwine $V$ exactly. For instance $(U\otimes U)Vf(x,y)=b\,e^{-ic(x+y)} f(b^2(x+y))/\sqrt{x+y}$. They preserve (1) precisely when $D(b^2s)=D(s)$ a.e.

* For constant $D$ the symmetry group, modulo the overall phase, is the full orientation-preserving affine group of the line. Its commutator subgroup is exactly the translations. The projection fixes which motions are translations but leaves a continuous freedom of units.
* For $D=1$ on $(0,1]$ and $D=2$ above, only translations remain. The squared weight of $w_{a,t}$ in the $2$-eigenspace of $D$ is $e^{-a^2}$. Pick $e^{-1}$, and a single line remains. [SingleLine](ModularTime/SingleLine.lean) proves the full real coordinate and the translation conclusion. The numerical choice here is an explicit normalization.
* More generally the logarithms of the admissible $b$ form a closed subgroup, by continuity of dilation on $L^1_{\rm loc}$ in log coordinates. A discrete nonzero subgroup permits a countable list of widths but no single invariant width. A constant is forced if all scales are admitted, by translation invariance in log coordinates.

For a selected width one may form the rays $[g+w_{a,t}]$ and planes spanned by $g+w_{a,t}$ and its time derivative. For $a=1$ these are precisely the readings and planes of the main construction. Here one needs the polar decomposition and this final prescription. In the main construction one gets the planes directly by the linear test (1) of that note.

## A perturbation that preserves translations but can remove the reading test

Replace $V$ in the graph by
$$
 V_k f(x,y)= k(x,y) f(x+y),\qquad
 k(x,y)=k(y,x),\qquad
 \int_0^s |k(x,s-x)|^2 dx=1\text{ a.e.}
$$
Assume $k$ measurable and nonzero a.e. It still gives an isometry. The ground ray is still unique. If $f\ne0$ in a product solution, $a\ne0$ and the integrable density $p=|f|^2$ satisfies $p*p=2|a|^2D^2 p$. Its Laplace transform $L(r)>0$ must obey $L(r)^2\ge 2|a|^2m^2 L(r)$. This contradicts $L(r)\to0$ as $r\to\infty$.

If the multiplication operator $D$ generates the full multiplication algebra, for example if its weight is strictly increasing, every symmetry fixing $g$ acts on $K$ by a measurable phase $u(x)$. The graph then demands $u(x)u(y)=u(x+y)$ a.e., giving precisely $u(x)=e^{-itx}$. Conversely these phases always work. Thus the translation group survives arbitrary such changes of $k$ including its phases, with this additional spectral condition on $D$. The [measurable sum-kernel proof](ModularTime/SumKernel.lean) applies locally to bounded phases too.

Yet $f\otimes f$ need not lie in the range for any nonzero $f$. For instance take $k(x,y)=e^{ix^2 y^2}/\sqrt{x+y}$. A solution $f(x)f(y)=k(x,y)F(x+y)$ would first force $|f|$ exponential by applying the sum-kernel theorem to moduli, so all factors are nonzero a.e. Write $f(x)f(y)=e^{ix^2y^2}G(x+y)$. Associating the product of three factors in the two ways forces
$$
 e^{i[x^2 y^2+(x+y)^2z^2-y^2 z^2-x^2(y+z)^2]}
   = \frac{(f/G)(x+y)}{(f/G)(y+z)}
 \quad\text{a.e.}
$$
The left exponent reduces to $2xyz(z-x)$. Fix $x+y$ and $y+z$ with unequal values. By Fubini, varying $y$ in their common interval must give a constant phase for a.e. such pair of sums. A nonconstant real polynomial on this interval cannot have constant complex exponential. This contradiction works for arbitrarily small nonzero multiples of the phase polynomial, even if restricted to a bounded range of sums containing an open set of triples and set to zero outside. In that version the operator-norm perturbation can be arbitrarily small.

The exact product test can therefore fail even though the time translation symmetry survives. This is one reason to distinguish reconstruction of the group, selection of a concrete observer, and stability of a decoder. The last part is a written argument. See the [related literature and scope](COMPARISON.md#9-what-was-known).

