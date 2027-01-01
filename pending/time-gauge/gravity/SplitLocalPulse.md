# A common short pulse from two vector bounds

Import `SplitLocalPulse` and open `ADM.Split.LocalPulse`. For bounded self-adjoint $A$ and a unit vector $u$ with $\langle u,Au\rangle=0$, assume $0<b\le\|Au\|$ and $\|A^2u\|\le C$ with $C>0$. Let $U(t)=\exp(-itA)$, written `evolve A t`. For $|t|\le b/C$,
$$\frac{b^2}{4}t^2\le 1-|\langle u,U(t)u\rangle|^2\le \|Au\|^2t^2\le Ct^2.$$
The upper bound on loss holds for all real times even without centering. At `time b C` equal to $b/C$, the theorem `pulse` gives return probability at most $1-\mathrm{gap}(b,C)$ with gap $b^4/(4C^2)>0$. Theorems `return_shift` and `pulse_shift` allow any real energy offset. Theorem `short_limit` handles varying generators and states with a common second-power bound.

The proof integrates the norm derivative of the unitary orbit twice. The first-order approximation has error at most $t^2\|A^2u\|/2$. Orthogonal projection off the initial ray retains the first-order term and contracts that error. No uniform bound on the operator norms is required.

Replay `SplitLocalPulseBase`, `SplitLocalPulseTaylor`, `SplitLocalPulseLoss`, `SplitLocalPulsePhase`, `SplitLocalPulse` after `SplitCap`.
