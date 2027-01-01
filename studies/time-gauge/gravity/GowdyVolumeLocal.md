# Dynamics with volume as time

The [unitary chart](GowdyVolumeUnitary.md) assigns a pair of wavefunctions of log area $b$ to each log-volume reading $c$. Two questions remain. Which pairs admit a strong time derivative, and how fast can the area information in them propagate?

## A generator specified by local equations

Let $\alpha=3/4$, let $C(b)=B(b)^\dagger B(b)$, and use the physical chart space of pairs $X=(f,g)$ with values in $E\oplus F$. Both entries are square integrable, with $g(b)$ in the closure of the range of $B(b)$ almost everywhere. Both $X$ and a candidate output $Y=(m,n)$ belong to this space. The [graph theorem](GowdyVolumeLocal.lean) proves
$$
 KX=Y
 \quad\Longleftrightarrow\quad
 \begin{cases}
 n=Bf/\sqrt\alpha ,\\
 f'=-i\big(P f+\sqrt\alpha B^\dagger g\big)+i\alpha m .
 \end{cases}
$$
The first equation holds almost everywhere. The second specifies the increments of a continuous representative of $f$ by interval integrals of the right hand side. That [representative is unique and tends to zero at both ends](GowdyVolumeLocalEnds.lean). No extra endpoint condition is imposed. The domain consists precisely of $X$ admitting such a $Y$. One cannot assume the summands of the second equation are separately square integrable on the entire line. No derivative of $B$ is required.

In particular $i\partial_c X=KX$ for strongly differentiable solutions. The lower block contains no $b$ derivative. The upper block is $(P-i\partial_b)/\alpha$ coupled to $g$ by $B^\dagger/\sqrt{\alpha}$. This constructs a self-adjoint realization of the signed constraint on the allowed data even when $B$ has a kernel.

The proof starts in momentum space. Multiplication by $k$ on its maximal $L^2$ domain is [the closure and the adjoint of its restriction to compact bands away from zero](GowdyVolumeOperatorCore.lean). The [resolvent](GowdyVolumeOperatorResolvent.lean) has norm at most $1/|\operatorname{Im} z|$ off the real axis. On a nontrivial fibre there is [no bounded extension](GowdyVolumeOperatorUnbounded.lean). [Transport through the unitary chart](GowdyVolumeBlockData.lean) preserves the core and self-adjointness. The local graph contains the core, is closed, and is symmetric by [integration by parts](GowdyVolumeLocalSymmetry.lean). These two inclusions identify the graph without an assumption about the uniqueness of a formal differential expression.

## How fast area can change

Suppose a state at volume $c$ has log area in $(a,b]$ with certainty. At $d\ge c$ it has log area in
$$
  (a,b+\tfrac43(d-c)]
$$
with certainty. [Both time directions](GowdyVolumeCausal.lean) hold for every admissible state, including those outside the generator domain.

[Sharpness](GowdyVolumeCausalSharp.lean) holds at each fixed model with a nonzero upper fibre. For an input supported in $(-\infty,a]$, the output above $b$ vanishes for every input exactly when $a+\tfrac43(d-c)\le b$. Below that boundary, for any $\epsilon>0$ some input of norm at most one transfers squared norm greater than $1-\epsilon$ above $b$. The proof uses a high momentum packet, the two-test [history law](GowdyVolumeSequence.md) and an exact input projection. This approximates the bound without requiring an exactly saturating state. The speed refers to two integrated geometry variables. It says nothing about the local speed of light or propagation between spatial points.
