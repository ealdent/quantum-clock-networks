# Uniform concentration for branch signals

Import `SliceBranchRisk`, namespace `ADM.Slice.Branch`. The event probability used throughout is `Sample.ev x (Sample.event K n S)`, equal by `Sample.event_born` to the sum of `Sample.prob` over the event.

For a self-adjoint contraction \(K\), unit state \(x\), positive resolution \(n\), threshold \(\alpha>0\) and real target \(v\), `avoid_bound` proves
\[
 \alpha^2 \Pr(S)\le \|(K-v)x\|^2 + 1/n
\]
whenever every raw outcome within \(\alpha\) of \(v\) lies outside \(S\). `capture_bound` gives the same bound on \(1-\Pr(S)\) when \(S\) contains the entire open band. These estimates follow by comparing the event's contribution to the quadratic loss with `Sample.loss_bound`.

For \(h\downarrow0\), suppose \(K_h\) are self-adjoint contractions, \(x(h,t)\) have norm one for \(|t|\le D\), \(n(h)\to\infty\), and the residual with \(v=f(t)\) vanishes uniformly on that interval. `loss_uniform` proves uniform decay of the raw quadratic loss. For every \(\alpha,\varepsilon>0\), `capture` and `avoid` give a common small-\(h\) threshold for all times and every qualifying event, yielding probabilities at least \(1-\varepsilon\) or at most \(\varepsilon\), respectively. The theorem does not require an inverse calibration, continuity of the target, or any assumption at \(h=0\).
