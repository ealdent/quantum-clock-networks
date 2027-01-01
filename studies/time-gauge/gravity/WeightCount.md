# Degree counting and algebraic scaling

[WeightCountUses.lean](WeightCountUses.lean) defines `Wheeler.Poly.Uses G`.
It checks the atom labels of a polynomial expression against a predicate
`G`. The derivation `delta id` preserves this condition.

[WeightCount.lean](WeightCount.lean) takes any assignments
$v_z : L \to \mathbb R$ indexed by configurations $z : Q$. Assume that
whenever an allowed expression vanishes for every $v_z$, the result of
applying `delta id` does too. This is the only assumption on the relations.
In particular the proof never assumes that a rescaled assignment is
realized by a configuration.

Fix $z$ and put $P(X)=p(Xv_z)$. The derivation acts on this polynomial by
$X\partial_X$, multiplying the coefficient of degree $j$ by $j$.
The expression $(\delta-i)p$ is again a relation at **all** configurations,
and the degree-$i$ coefficient at $z$ vanishes. Induction on a finite set
of possible degrees for $P$ makes $(X\partial_X-i)P=0$. Only the monomial
of degree $i$ can remain, and $P(1)=0$ kills it. The base case is empty
coefficient support.

* `zero_ray` proves the polynomial identity $P=0$ coefficient by coefficient.
* `zero_scaled` gives $p(c v_z)=0$ for every real $c$.
* `zero_at_origin` specializes to $c=0$ when $Q$ is nonempty.

Nonemptiness matters only for the last statement. With no configurations
the constant expression $1$ satisfies the premise of vanishing everywhere,
while its value at zero is still $1$.
