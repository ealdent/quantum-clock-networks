# Can moving states rescue the normal constraint?

For the grid operator \(H_j=W.\mathrm{action}(\mathrm{normal}\ f,j)\), a positive answer would require a family of inputs with a nonzero norm limit and controlled outputs. The [moving-state theorem](SplitMomentGraph.lean) rules this out for every nonzero smooth real lapse \(f\). Inputs can depend on the grid and have infinite Fourier support.

## Exact rate

Let \(N=2(j+10)+1\), \(S=N^3\), and \(s_j=S^{9/2}/32\). The site field amplitude is \(t=\sqrt{S/2}\). Write \(V\) for the [strictly positive variance](SplitPeak.md) of the unit-amplitude kinetic polynomial at one site and \(\sigma_f^2=V\,\mathrm{avg}(f^2)\). This uses the periodic spatial average. The scale follows from the degree-ten kinetic density, \(s_j=t^{10}/\sqrt S\). See [speed_factor and A_eq](SplitMomentScale.lean).

Fix any dense embedding \(J\) of the polynomial states preserving their Gram product. The only domain condition on \(x_j,y_j\) is

\[
      \langle Ju,y_j\rangle=\langle JH_j u,x_j\rangle
      \qquad\text{for every polynomial }u.
\]

For instance, if there is a symmetric extension of the polynomial action, take \(x_j\) in its domain and \(y_j\) its image. For \(x_j\to v\) in norm, every sequence of complex scalars \(z_j\), and even corrections \(b_j\) for which \(b_j/s_j\) converges in norm, `uniform_lower` gives

\[
  \liminf_j\frac{\|y_j-b_j-z_j x_j\|}{s_j}
       \ge \sigma_f\|v\|.
\]

The bound holds uniformly in the scalar at sufficiently large cutoffs. With \(z_j=b_j=0\), `sharp` constructs polynomial inputs approaching every \(v\) which attain the bound in the limit. Their normalized outputs tend weakly to zero. In particular a bounded forcing term in \((H_j-z_j)x_j=b_j\) is incompatible with a nonzero strong input limit. The [abstract proof](SplitRecovery.md) uses symmetry, convergence of the unscaled forms, a limiting second moment and control of the fourth moment.

## Where the rate comes from

1. Normalize the fields at each site. Between fixed polynomial states, [external Fourier factors](SplitCloud.md) give at least one inverse amplitude per uncontracted letter.
2. The derivative weights in the [curvature stencil](SplitCost.md) grow at most as \(N^2\). Its two fewer field factors give a factor \(1/t^2\), leaving an error of order \(1/N\) per nearby pair. [Two-cell estimates](SplitMomentCell.md) give a stronger \(1/S^2\) bound for separated pairs.
3. A site has at most 729 possible neighbors. [The row estimate](SplitMomentRow.lean) bounds the summed error by a constant times \(729/N+1/S\). The remaining diagonal contribution is \(V\) times the sample mean of \(f^2\).
4. Counting [ordered quadruples](SplitMomentFour.md) bounds the fourth moment. [The resulting theorem](SplitMoment.lean) applies to the actual regulated normal.

## Clock implications

If strongly continuous unitary groups with the prescribed derivatives on polynomial vectors exist at each cutoff, even their return probabilities cannot approach those of a unitary group almost everywhere on any interval starting at zero. A continuous unit ray limit is also excluded on every open interval. See [the ADM statements](SplitMomentPulse.lean) and [weak Schrödinger equations](SplitRecoveryPulse.md).

Other representations, genuinely operator-valued changes in the generator and distributions outside the Hilbert space remain open.
