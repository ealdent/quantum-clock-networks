# A clock carried by Einstein–Rosen radiation

Local mathematical study, 29 December 2026. The reduction and quantization convention come from the sources below. The proof files check consequences of that model. No priority claim or external review.

**The result.** Prepare a normalized wave state \(\Psi\) and keep the preparation and detector fixed. Write \(P_t=e^{-itH}\), \(A_T=e^{-iTH_0}\) and \(F_\Psi(t,T)=|\langle A_T\Psi,P_t\Psi\rangle|^2\). If the state has any nonvacuum component, then

\[
 \forall t\ne0\quad \sup_{T\in\mathbb R} F_\Psi(t,T)<1,\qquad
 \lim_{|t|\to\infty}\ \sup_T |F_\Psi(t,T)-p_0^2|=0 ,
 \qquad p_0=|\langle 0|\Psi\rangle|^2.
\]

The late-time statement also holds for the vacuum. The first gap depends on the packet and time. Even choosing \(T\) separately for each state and each reading cannot remove it. This is a statement about rays, so global phases do not matter. A projector onto \(P_t\Psi\) accepts the physical state with certainty and an auxiliary state with probability \(F_\Psi(t,T)\). The construction below gives **one countable family** of distinguishable readings fixed in advance.

## What time means here

The Lorentzian vacuum metric in the polarized cylindrical reduction is
\(ds^2=e^{\gamma-\psi}(-dT^2+dR^2)+R^2e^{-\psi}d\theta^2+e^\psi dZ^2\).
The radiative metric field satisfies \(\psi_{TT}-\psi_{RR}-\psi_R/R=0\).
In \(c=\hbar=8G_3=1\) units, \(\gamma_\infty=H_0=\tfrac12\int_0^\infty R(\psi_T^2+\psi_R^2)dR\).
The auxiliary \(T\) linearizes the wave equation. The physical \(t\) generates unit asymptotic time translations. On a classical solution \(T=e^{-H_0/2}t\), with a common origin.

In the selected quantization \(H=f(H_0)\), \(f(E)=2(1-e^{-E/2})\). The \(n\)-particle wavefunction has \(E=\sum_i k_i\), \(k_i>0\), and picks up \(e^{-it f(E)}\). Apply \(f\) once to the total. The derivative \(f'(B)=e^{-B/2}\) sets the classical rate, while adding energy \(d>0\) to background \(B\) gives the smaller quantum beat
\(f(B+d)-f(B)=e^{-B/2} f(d)<e^{-B/2}d\).
The phase of a quantum packet is not computed by substituting an expectation value into the classical lapse.

- [Ashtekar & Pierri, §§II–III, Eq. (10)](https://arxiv.org/pdf/gr-qc/9606085#page=7) separate gauge generators from the energy at the boundary. [Their discussion on p. 17](https://arxiv.org/pdf/gr-qc/9606085#page=17) cautions against identifying the quantum evolution parameter with a local spacetime clock.
- [Barbero, Mena Marugán & Villaseñor, §III.B, Eqs. (9)–(15) and pp. 5–6](https://arxiv.org/pdf/gr-qc/0304047#page=4) give the units, metric, time conversion, finite gap and multiparticle phases used here.
- [Barbero, Garay & Villaseñor, pp. 10–11](https://arxiv.org/pdf/0808.2561#page=10) specify \(L^2(dk)\), symmetric Fock space and the spectral prescription. [§V, pp. 13–15](https://arxiv.org/pdf/0808.2561#page=13) already compares coherent states with particular free evolutions. Here the quantifier covers **all** scalar \(T\) at once and arbitrary normalizable states. For a coherent state the surviving overlap amplitude is its vacuum probability, consistent with their leading term.

## How the proof works

For a flat one-particle density \(1/w\) on \((a,b]\), \(0\le a<b\), \(w=b-a\), \(c=(a+b)/2\), put \(q=|t|e^{-a/2}w^2\). Lean checks

\[
 1-F(t,t e^{-c/2})\le q^2/1280,
 \qquad F(t,T)\le {64 e^{w/2}\over q}\quad(t\ne0,\ \text{every }T).
\]

The first estimate integrates the squared phase error about the center. For the second, the phase derivative \(t e^{-k/2}-T\) is monotone. Where its magnitude exceeds \(D=\sqrt{|t|e^{-b/2}}\), integration by parts bounds each tail by \(2/D\). The middle has length at most \(4/D\). This is a direct [van der Corput argument](https://arxiv.org/pdf/math/0311013#page=5). The constants need not be optimal. For bounded widths the two estimates identify the scale \(e^{a/2}/w^2\). Narrow packets can track a scalar time throughout any prescribed finite window.

Interval estimates extend by measurable-set induction and \(L^1\) closure. The approximation error is bounded by the \(L^1\) error uniformly in **both** times. This proves decay for all cross densities \(\overline\psi\phi\). For multiple quanta, split off one momentum \(k\) and call the remaining total \(B\). Conditional on the others, physical time for this integral becomes \(t e^{-B/2}\), up to a common phase. Fubini and dominated convergence work even with unbounded \(B\), correlations and countably many particle sectors. Only the vacuum amplitude contribution survives.

For the fixed-time statement, choose \(r\in\mathbb N\) so \(|rt|\) exceeds the threshold for overlap below \(1/2\) on the normalized excited part. Commuting unitaries give
\(\|P_{rt}\psi-z^r A_{rT}\psi\|\le r\|P_t\psi-z A_T\psi\|\)
for \(|z|\le1\). The left side is at least \(1/2\) for every \(T\). Choosing the best projection coefficient gives a fidelity gap at least \(1/(4r^2)\) for the excited part and \((1-p_0)^2/(4r^2)\) for the total state.

## A bounded packet with exact records

For \(N\ge2\), \(j=0,\ldots,N-1\), let \(r_j=(N+j)/(2N)\) and
\(k_j(x)=-2\log[r_j(1-x/(2N))]\), \(0<x\le1\).
The bands are disjoint in \(0<k\le2\log4\), independently of \(N\).
Set \(\psi_N(k)=\sqrt{e^{-k/2}/r_j}\) on band \(j\), zero elsewhere. The Jacobian gives \(|\psi_N|^2dk=dx/N\) on each band.

At \(t_m=4\pi N^2 m\) the physical phase is exactly \(e^{-2\pi i m(N+j)x}\). The vectors \(P_{t_m}\psi_N\), \(m\in\mathbb Z\), are orthonormal. Physical evolution by one step takes each to the next. A single projective measurement onto those rays, with a complementary outcome, reads the sample exactly. At any specified **nonzero** label, the probability under every auxiliary time or probability mixture of times is at most \(1/N\). Increasing \(N\) costs finer bands and longer sample spacing.

A related binary test projects the \(N\) amplitudes at each offset \(x\) onto the physical phase vector for the chosen label, then integrates over \(x\). It accepts the target with probability one and every free-time mixture with probability **exactly** \(1/N\). Free phases factor into one common offset phase times constant band phases. Fourier orthogonality removes all off-diagonal terms in this test. Different binary tests need not be jointly measurable. The orthonormal ray measurement above avoids that issue.

## Limits and checks

- The pure vacuum never moves. Two hypothetical exact spectral lines would admit an exact secant rescaling up to phase. Such lines are not normalizable positive-energy eigenstates here. All momentum-bin probabilities agree under both evolutions. The detector needs coherence between energies.
- The projectors are ideal global observables of the reduced theory. No local detector, preparation cost, proper-time measurement, or relational clock in a closed universe is constructed. A simultaneous transformation of state and detector is a different comparison. Discrete orthogonal readings do not imply a self-adjoint canonical time operator.
- Lean builds strongly continuous unitaries on \(L^2\), one-particle examples and the countable union of ordered positive-particle momentum sectors. The estimate applies to the larger space and hence to its symmetric subspace. The identification with symmetric Fock space, the gravitational reduction, ordering choice and interpretation of \(t\) are external inputs. Vacuum is included by the orthogonal-sum overlap formula. No unrestricted constraint algebra or solution of full Lorentzian gravity is claimed.
- [RadiationRecords](RadiationRecords.lean) imports the full calculation. The [shared verifier](../verify.py) checks its dependencies and the [independent quadrature](quadrature.py) in the original momentum variable. The finite numerical examples test the formulas at the sampled inputs. The uniform estimates are theorems.
