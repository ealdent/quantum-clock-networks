# An observable for the three-wave interaction

`WaveParity.one_counter` in `TorusParity` uses one input preparation and a single yes/no measurement on the physical Hilbert space. Yes means an even number of quanta at **one** outgoing polarized site \(k\), summing its two circular modes. All other occupation numbers can be ignored. A short delay separates the Einstein evolution from an entire class of time-dependent alternatives with a prescribed generator bound.

## Preparation and sign

Use the interior [three-wave experiment](TorusWaveRead.md) at launch log scale \(s\). Let \(h=\hbar\), \(\kappa=-4/c\), \(v=(r-s)/h\) and \(\nu_d=\kappa(K-L)\), where \(K,L\) are the energies at signs \(+++\) and \(++-\). The two positions in this construction are exact *initial* vacuum data. The evolution tested here is the quantization of the continued reduced Hamiltonian. The interval \(v=O(1)\) shrinks in \(r\) as \(h\to0\).

Let \(P_k=(-1)^{n_{k,+}+n_{k,-}}\). Take the normalized neutral packet \(x=p_h\) at \(++-\) and apply
\[
 W_k=\frac{1+iP_k}{\sqrt2},\qquad
 \Pi_k=\frac{1+P_k}{2}.
\]
\(W_k\) prepares the state. \(\Pi_k\) is the measured projection after evolution. `launch_norm` uses the reality of \(\langle x,P_kx\rangle\), so no orthogonalization or normalization correction is needed. `counting` identifies the Born probability with the sum of squared coefficients over the entire even sector. For small \(h\), the preparation has no vacuum component, no homogeneous excitations and support in the six circular slots of the triangle, with \(h|\mu|\le C d^2\) for the same admissible \(C\) as in the two-arm experiment.

`transport` and `reflected` send the localized packet to the other sign by \(P_k\). Its overlap with the original packet tends to zero by their distinct launch energies. For
\[
 F_h(v)=\|\Pi_k U_h(s,s+hv) W_k x\|^2
\]
`signal` proves
\[
 \sup_{0\le v\le D}
 \left|F_h(v)-\frac{1+\sin(\nu_d v)}2\right|\longrightarrow0
\]
for every fixed \(D\ge0\). The sign uses \(+iP_k\) at preparation. `error` bounds this difference by \(3\delta\) if the overlap and each of the two errors in approximating the transported packets by their launch phases are at most \(\delta\).

The result applies to any fixed positive frame widths, any sequence of finite spatial cutoffs eventually retaining the triangle, the full continuum operator and the specified exterior perturbations. More generally `resolve` only asks for `WaveRead.Correct`. The preparations are common. Thresholds may depend on the path family. `one_counter` also gives the nonzero limit of \(\nu_d/d^3\) from the mixed Einstein derivative as \(d\downarrow0\). This is an ordered limit, with \(h\) taken small at fixed \(d\).

## Which generators this tests

On the full neutral sector take the operator-norm closed complex linear span \(\mathcal B\) of all bounded terms respecting the parity of **at least one** of \(i,j,k\). A term respects \(P\) if
\(\langle Py,BPy\rangle=\langle y,By\rangle\) for all neutral \(y\). Commuting with \(P\) suffices. The respected site can vary from term to term. This includes invariant bounded anti-Wick terms that omit any one of the three sites or are even in that site's two circular modes, with arbitrary spectators (`physical_even`, `spectator`).

The crucial exact identity is `linked`. On any neutral vector supported on the triangle,
\(P_i x=P_j x=P_k x\).
This follows from two spatial translations by half wavelengths. Consequently
\[
 \Delta_x(B)=\langle P_kx,BP_kx\rangle-\langle x,Bx\rangle=0
 \quad(B\in\mathcal B).
\]
The image \(Bx\) may leave the triangle. For the Einstein launch operator \(H_h(s)\), `difference` gives \(\Delta_x\to K-L\). Since \(\|\Delta_x\|\le2\), `distance` gives a lower limit of at least \(|K-L|/2\) for its norm distance to \(\mathcal B\).

`initial` proves exactly
\(F'_h(0)=\kappa\,\mathrm{Re}\,\Delta_x(H_h(s))/2\)
at every \(h>0\). This derivative vanishes for every competing launch term and triangle input. `full_slope` proves \(F'_h(v)\to\nu_d/2\) jointly as \(h\downarrow0,\ v\to0\), independently of the curve convergence above. Thus `parity_clock` gives a two-sided interval independent of small \(h\) on which the change in probability is at least \(|\nu_d|/4\) times the change in \(v\).


## One finite delay

Allow a time-dependent self-adjoint competing Hamiltonian in \(\mathcal B\) throughout the experiment, including \(h\)-dependent choices. The norm of the generator in \(v\), including its own rate factor, must stay below a fixed \(M\ge0\). No bound on its rate of change is used. The evolving unit vector moves by at most \(Mv\). At the unchanged input the instantaneous probability derivative would still be zero. The quadratic-form difference gives
\[
 |F_h^{\rm alt}(D)-F_h(0)|\le2M^2D^2
\]
(`suppression`). This allows indirect transitions through other modes.

Choose \(D>0\) within the clock interval with \(2M^2D<|\nu_d/2|/16\), and set \(\eta=D|\nu_d/2|/16\). The starting probability tends to \(1/2\). For all sufficiently small \(h\), `contrast_at_delay` gives
\[
 |F_h(D)-1/2|\ge7\eta,\qquad
 |F_h^{\rm alt}(D)-1/2|\le2\eta .
\]
After \(N>0\) independent repetitions select the Einstein side if the even frequency differs from \(1/2\) by more than \(4\eta\). `shots` bounds either error by \(1/(4N\eta^2)\).

This is a test of a specified interaction class. Other interactions odd in all three sites could produce the same response. An unbounded competitor or one with a diverging generator bound is outside the uniform delay result. The proof assumes the ideal state preparation and measurement. It does not construct a local laboratory device or discriminate quantum gravity from every classical model.
