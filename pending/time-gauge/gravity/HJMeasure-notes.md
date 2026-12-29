# A strong graph obstruction in configuration-space L²

Let $q:\Omega\to Q$ be any family of smooth admissible ADM configurations on a measure space $(\Omega,\mu)$. Assume that $\mu$ is nonzero and that every polynomial wave sampled along $q$ is measurable up to null sets and belongs to $L^2(\mu)$. In particular the constant wave belongs to this domain. Define $Jp=[p\circ q]$. No density or injectivity of $J$ is assumed.

Write $V[f]$ for integrated volume smeared by $f$, and $s_k(x)=\sin(k x^0)$. On the original mixed-Hessian domain, the probes $p_k=V[a s_k]V[s_k]p$ satisfy, for fixed lapse $N$, profile $a$, scalar interaction and cosmological constant,

$$
Jp_k\longrightarrow0,
\qquad JH_Np_k\longrightarrow\tfrac38 J(V[Na]p)
$$

in Hilbert norm. For $p=1$ and $a=N\ne0$, the second limit is a nonzero vector because $V[N^2]$ is strictly positive at every smooth configuration. This includes sign-changing lapses.

[HJMeasureBounds.lean](HJMeasureBounds.lean) controls the seed case by $|V[a s_k]|\le V[a^2+1]$ and the analogous bound for $s_k^2$. This bounds the kinetic term and the multiplication potential by fixed polynomial waves. [HJSampling.lean](HJSampling.lean) applies dominated convergence to the squared norms, handling almost-everywhere equivalence explicitly. [HJMeasure.lean](HJMeasure.lean) proves the seed result, nonclosability and failure of symmetry.

In particular, the norm closure of the sampled input-output relation contains $(0,y)$ for a nonzero $y$. If a partial linear operator represents all sampled polynomial actions, its graph closure cannot be another partial linear graph. The proof uses the defining graph condition for closability. Even without an operator on equivalence classes, the symmetry identity on the polynomial inputs fails by testing against the limiting polynomial.

[HJMeasurePoly.lean](HJMeasurePoly.lean) and [HJMeasureWeighted.lean](HJMeasureWeighted.lean) extend norm convergence to arbitrary polynomial weights $p$. The first commutator depends on the rapidly varying smearing through the volume momentum. Its coefficient is the smearing times a fixed local density without derivatives of that smearing. A polynomial bound on this density extends through the product rule. Consequently every vector $\tfrac38 J(V[Na]p)$ occurs over zero in the graph closure.

These conclusions concern positive measures on smooth configurations containing the full sampled polynomial domain in $L^2$ and the stated operator prescription. They do not exclude other domains, rough configurations, renormalized operators, or inner products that are not sampled configuration measures.
