# Can collapse let a silent detector absorb the only packet?

**Under the same coupling, exact silence forbids absorption for a finite detector with a full-rank memory and a channel preserving the identity.** This includes both unitary exchange and ordinary projective collapse averaged over all outcomes. A stronger result rules out even a memory record for a thermal detector under a thermal-state-preserving operation. An explicit alternative rule permits both silence and absorption, at a computable cost.

This is a separate contact test of the [observer model](../memory/README.md). The three configurations of [the dial](README.md) alone do not specify a response to a vacuum probe. The two probes below are arguments of the same mathematical map. They are not an ordered pair of events. We do not derive an activation of that map. The term “silent” means zero probability of putting a quantum into the empty mode under this coupling. An isolated observer who radiates nothing in the absence of the coupling might fail this stricter test.

## 1. Exact balance with and without collapse

Take a field bit of gap $\Delta>0$ and the complete finite detector $M$ with Hamiltonian $H_M$. Write $\Pi_x=|x\rangle\langle x|$, $P_x=\Pi_x\otimes I_M$, and let $\tau$ be its normalized thermal state proportional to $\exp(-\beta H_M)$ at finite inverse temperature $\beta\ge0$. In each probe the detector state is the same and independent of the field. It may be maximally mixed. Put

$$
r=\exp(-\beta\Delta)>0,\qquad
\gamma=\frac{\Pi_0+r\Pi_1}{1+r}\otimes\tau .
$$

Assume a trace-preserving quantum channel $\mathcal E$ with $\mathcal E(\gamma)=\gamma$. An energy-preserving unitary has this property. So does projective collapse $\rho\mapsto\sum_j Q_j\rho Q_j$ when each projector commutes with the total bare Hamiltonian, since it then commutes with $\gamma$. Any composition still fixes $\gamma$. A specially selected outcome alone need not. Reporting that outcome to a separate register would add a physical resource.

Let $\rho^x=\mathcal E(\Pi_x\otimes\tau)$, $\sigma_x=\operatorname{tr}_{\rm field}\rho^x$, $f=\operatorname{tr}(P_1\rho^0)$ and $a=\operatorname{tr}(P_0\rho^1)$. Thus $f$ is emission on the empty probe and $a$ is absorption on the occupied probe. Linearity gives
$$
\rho^0+r\rho^1=(\Pi_0+r\Pi_1)\otimes\tau .
$$
Taking its occupied probability and its detector marginal gives
$$
f=r a,\qquad \sigma_0+r\sigma_1=(1+r)\tau .
$$

For any detector effect $0\le T\le I$, set
$$
u=\operatorname{tr}(T\sigma_0),\quad v=\operatorname{tr}(T\sigma_1),\quad
b=\operatorname{tr}[(\Pi_1\otimes T)\rho^0],\quad
d=\operatorname{tr}[(\Pi_0\otimes T)\rho^1].
$$

The empty block gives $\operatorname{tr}(T\tau)=u-b+rd$. Eliminate $\tau$ to obtain
$$
r(u-v)=(1+r)(b-rd),\qquad 0\le b\le ra,\quad 0\le rd\le ra .
$$
Maximizing the absolute difference over detector tests proves
$$
\boxed{\ V=\tfrac12\|\sigma_0-\sigma_1\|_1\le\min(1,(1+r)a)
=\min(1,(1+r)f/r).\ }
$$

Thus $f=0$ implies $a=V=0$. A detector test alone cannot distinguish the probes at all. This bound is attained up to $V=1$ by partial exchanges with a detector bit of the same gap, including the full exchange at $a=1/(1+r)$. At small positive $r$, silence must be correspondingly exact to get a useful bound. The case $r=0$ is excluded. Vanishing mean energy exchange at thermal probe weights is automatic even when $V=1$.

## 2. How much depends on temperature?

For an arbitrary full-rank detector state $\tau$ with smallest and largest eigenvalues $m>0$ and $M_{\max}$, suppose only that the trace-preserving channel is unital, meaning $\mathcal E(I)=I$. The summed weights match because
$$
t=\operatorname{tr}(P_1\mathcal E(P_0))
=\operatorname{tr}P_1-\operatorname{tr}(P_1\mathcal E(P_1))
=\operatorname{tr}(P_0\mathcal E(P_1)).
$$
Order preservation gives $f\ge m t$ and $a\le M_{\max} t$. Consequently $a\le(M_{\max}/m)f$ regardless of energy conservation. This proves the absorption obstruction for ordinary outcome-averaged projection, even in a rotated basis. It does not forbid detecting the quantum without absorption. A controlled sign change on a correlated nonthermal detector gives a silent record as shown in [the memory analysis, §6](../memory/README.md). Correlations already present between the probe and detector can also invalidate the independent-probe inference.

## 3. A sharp escape that uses no pure blank

For any channel define the change in the thermal reference $\delta=\tfrac12\|\mathcal E(\gamma)-\gamma\|_1$. Testing the occupied field gives
$$
\boxed{\ |f-ra|\le(1+r)\delta.\ }
$$
At strict silence this lower bounds how far the operation must move the reference if it absorbs.

Consider a detector bit with the field gap. In field–detector order keep $00,01,11$ fixed and send $10$ to $01$. Precisely, use one matrix $|g(i)\rangle\langle i|$ for each basis string $i$ in the channel sum, with $g$ this mapping. Each term respects total energy. Two different inputs have the same output. The map fails to preserve the identity on their common energy shell.

Write $u=1/(1+r)$, $v=ru$. The normalized thermal weights $(u^2,uv,uv,v^2)$ become $(u^2,2uv,0,v^2)$. Hence $f=0$, $a=u$, $\delta=uv$ and $(1+r)\delta=ra$. The detector remains thermal on the vacuum probe and is certainly excited on the occupied probe, so $V=u$. This saturates the defect test for all $0<r\le1$.

This rule chooses a favored output within a degenerate energy sector. It could be postulated, or a reversible implementation would have to account for the distinction lost to another system. Ordinary projection with all outcomes retained in the statistics does not implement it on the closed pair. The rule supplies a direction of information loss rather than deriving one from a click.

[Silence.lean](Silence.lean) checks the scalar balance, silence implication, record inequality, reference defect, support implication and saturation identity. The channel reductions are written proofs. [check.py](check.py) checks 110 energy-preserving projective examples and ten equality cases using exact fractions.
