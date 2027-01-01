# A neutral quantum clock on genuinely inhomogeneous data

Import `TorusStripeRead` and open `ADM.Quantum.TorusAtlas.Stripe`. The main results are `quantum_clock`, `refining_clock` and `arbitrarily_small`. The proofs use the exact infinite-dimensional clipped anti-Wick dynamics. No classical evolution through the initial stripe is assumed.

## What is measured

Use the stripe from `TorusStripe.md`, with log scale \(s\), branch \(c=-4H\ne0\), \(\Lambda=3H^2\), and \(f=p\cos x^0\). Supply an infinite atlas \(u\), an admissible clipping window of radius \(a>0\), and the two width conventions `β`, `ρ`. The sufficient restrictions are \(0<|p|\le 1/40000\) and the free momentum norm at most \(a/4\). They hold in a punctured neighborhood of zero. Bounds below are for fixed nonzero amplitude.

The symbol is a signed geometric integral,
\[
 {\cal T}=H\left\langle \pi^{ij}R_{ij}
       -\tfrac12(\pi^{ij}q_{ij})q^{kl}R_{kl}\right\rangle .
\]
The reference scale stays fixed in the detector. The Hamiltonian evolves with elapsed log scale \(t\). The detector receives no input telling it the unknown \(t\). The full `clock` decodes all labels with the equivariant clip and evaluates this integral using the atlas momentum correction. A `sensor` first keeps the homogeneous shears and a finite set \(S\) of polarization sites, then evaluates the same nonlinear integral with the full atlas correction. Both are bounded and translation invariant. They act on the exact translation-neutral Hilbert space. The restriction to \(S\) is in the detector alone. Two polarizations at the fundamental axial wavevector, `stripeSites`, suffice.

For \(h=\hbar>0\) each detector is dilated by \(\sqrt h\) on the quantum labels. The initial state is `input β ρ s H p h`, a normalized projection of the canonical coherent vector onto zero total translation charge. The proof uses arbitrary fixed widths. The evolved state `packetState` is the actual continuum propagator from \(s\) to \(s+t\) at rate \((-4/c)/h\). The dynamics and the packet live on the full neutral space.

## Two notions of accuracy

Both the full and finite readings concentrate at zero at launch in the sense \(\|D_h\psi_h\|\to0\). For each fixed \(S\supseteq\)`stripeSites`, write \(m_h(t)\) for the evolved mean of the finite detector. Lean proves
\[
 \lim_{(h,t)\to(0^+,0)}m_h'(t)
    = L=\frac{6H^2e^s p^2}{6+p^2/2}>0 .
\]
The derivative is the exact Heisenberg commutator, taken before passing to the limit. The stronger Hilbert norm estimate for the commutator is `joint_sensor`. There exists a fixed \(0<\delta<a\) so that, for all sufficiently small \(h>0\) and \(-\delta\le x\le y\le\delta\),
\[
 \frac L2(y-x)\le m_h(y)-m_h(x)\le\frac{3L}{2}(y-x).
\]
This gives an ensemble clock on a fixed interval. The same statement holds for every localized family at this launch. The interval may depend on the family, resolution, widths, window and stripe.

For the specified projected packets there is also a single-measurement statement. Fix any real \(0<b<1/2\). At elapsed time \(t=h^b x\), measure the invariant anti-Wick symbol divided by \(Lh^b\). This calibration uses the known launch data. The same real-valued measurement is used for every \(x\). For every \(\epsilon>0\) and every finite \(R\ge0\),
\[
 \lim_{h\downarrow0}\sup_{|x|\le R}
     \Pr_{h,x}\left\{ |\text{outcome}-x|\ge\epsilon\right\}=0.
\]
Distinct rescaled times give asymptotically orthogonal physical rays, including opposite signs. This is a shrinking time window. The proof gives no sharp lower bound on achievable resolution and makes no assertion at \(b=1/2\).

The probability law `born` is the pushforward of the full coherent phase-space measure weighted by the squared analysis amplitude. `born_probability`, `event_probability`, `born_integrable` and `born_mean` identify a probability measure on the line, every Borel event with a bounded physical effect, and its finite first moment with the detector expectation. This is an anti-Wick measurement. It can have additional variance compared with the spectral measurement of its first moment. `Schedule.uniform_miss` controls this additional noise as well.

## Proof ingredients

* Joint regularity of the metric, Ricci tensor and corrected momentum gives two Banach derivatives of the torus integral by differentiating on a compact cell. At the flat launch, Ricci vanishes. This removes the momentum variation from the first derivative. The canonical metric speed is supported on the retained modes. Evaluating the bracket there gives \(L\) exactly, including the homogeneous shear.
* `Control.barrier` averages a smooth finite bump over the residual translations. The resulting nonnegative cylinder vanishes on the target orbit and is one on any invariant event missing the chosen neighborhood. The physical commutator estimate bounds the time variation of its expectation independently of small \(h\). This gives joint concentration for bounded continuous invariant symbols near launch. Applying it to the full Hamiltonian bracket with the finite sensor controls the exact derivative. No finite-dimensional classical trajectory is substituted.
* Differentiating \(U(t,0)D_h U(0,t)\) with the source and target convention of `TorusUnitary.Path` bounds the evolving root mean square error by the initial norm plus the integrated commutator error. The coherent analysis residual controls the added anti-Wick noise. Markov's inequality then gives `Schedule.miss_bound`. With the schedule error \(\eta_h\to0\), the bound is \((\eta_h(2+|x|)/(L\epsilon))^2\) when \(|x|\eta_h\le1\).
* Equal moduli of the opposite charged labels at launch allow their Poisson occupations to be rounded together while keeping total charge exactly zero. `Atom.cost` gives a polynomial lower bound on the probability of the neutral projection, with exponent the number of retained launch slots. At every radius \(d h^b\) with \(d>0\), the suppressed Gaussian tail wins against that polynomial. Local Lipschitz continuity then gives instrument error \(o(h^b)\) at launch. The anti-Wick noise is \(O(\sqrt h)\) for each fixed resolution.

## Limits of the claim

`refining_clock` also permits a sufficiently slow exhaustion of the sites depending on \(h\). Its uncalibrated operators converge in norm to the uncut detector. The same slope limit at zero and the single-measurement statements hold for the selected sequence of detectors. Operator-norm convergence alone does not transfer the derivative or the \(h^{-b}\) decoding estimate to the fully uncut observable. Its strong launch concentration is verified separately. The fixed monotonicity interval is proved for each fixed finite resolution.

The geometric integral satisfies the earlier spatial transport identities. Finite resolution and clipping are choices in the reduced translation-invariant quantization. The clock is calibrated against a supplied log-scale dynamics, with the orientation and branch chosen. These results establish a quantum readout of that evolution. They do not select a unique time from unreduced quantum constraints or prove existence of a smooth classical stripe spacetime.

All 28 new Lean modules were checked incrementally with `lean -j2 --trust=0 -DwarningAsError=true`. The entry theorem axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.
