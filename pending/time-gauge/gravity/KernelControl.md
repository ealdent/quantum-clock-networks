# When the ADM normal has a unique limit

The polynomial graph ambiguity in [GRAPH.md](GRAPH.md) disappears under a
specific regularity condition on the approximating waves. The result uses
the same Einstein–scalar normal, including its mixed-Hessian ordering.

Fix one smooth configuration \(z\). For complex polynomial waves \(F_n,F\),
write \(K^{ij}_n(x,y)\) for the regular two-point kernel of the configuration
Hessian of \(F_n\) at \(z\). The indices range over the metric components
and the scalar. [KernelControlWave.lean](KernelControlWave.lean) proves
that this kernel is independent of polynomial presentation.

[normal_limit](KernelControl.lean) uses two assumptions.

* The values converge at \(z\), and the second directional derivatives
  converge there for every fixed pair of smooth variations with disjoint
  spatial supports. These are ordinary iterated derivatives along the
  configuration curves. Convergence in all the tests of [GRAPH.md](GRAPH.md)
  suffices for this part.
* At each \((x,x)\) and for each \(i,j\), the family \(K_n^{ij}\) is
  equicontinuous in both spatial arguments. For every \(\epsilon>0\) there
  is one neighborhood of \((x,x)\) where
  \( |K_n^{ij}(u,v)-K_n^{ij}(x,x)|<\epsilon \) for every \(n\).
  The neighborhood may depend on \(z,x,i,j,\epsilon\). This assumes no
  convergence of the values \(K_n^{ij}(x,x)\).

For any fixed smooth lapse \(N\), interaction and cosmological constant,
the conclusion is \((H_NF_n)(z)\to(H_NF)(z)\). The stronger
[vanishing_split](KernelControl.lean) permits arbitrary separations
\(d_n\to0\) in the point-split normal on the left. No rate relates the
two limits. For a nonzero limiting separation \(a\), [moving_split](KernelControl.lean)
uses equicontinuity along \((x,x+a)\).

## Why the diagonal is determined

[KernelControlWindows.lean](KernelControlWindows.lean) constructs two
smooth nonnegative periodic weights of unit mean with disjoint supports
inside any prescribed pair of neighborhoods on the torus. This works
even at coincident centers and across the seam of a period cell. A
smooth cutoff of \(\sum_j(1-\cos(y_j-x_j))\) gives the local weights.

On these separated variations all contact terms vanish, regardless of
differential order. The measured second derivative is a weighted double
mean of a kernel entry. Choose the neighborhoods first so that both the
family and the target vary by less than \(\epsilon/4\). The tests are now
fixed, so their measured means converge. Two mean estimates give kernel
convergence at the chosen pair, including on the diagonal.
[KernelControlRecovery.lean](KernelControlRecovery.lean) obtains joint
convergence also as the pair moves. [KernelControlTrace.lean](KernelControlTrace.lean)
contracts with the actual metric-dependent kinetic symbol. Compactness of
the common period cell makes the contracted densities converge uniformly,
so the finite trace and spatial average pass to the limit.

## Consequences and scope

[KernelControlGraph.lean](KernelControlGraph.lean) proves that among
polynomial inputs and outputs the controlled sequential graph is exactly
the original graph. Even one nonzero lapse with zero limiting output
forces the input limit to vanish, by the existing polynomial injectivity
theorem. Adding a single rapidly oscillating volume integral to an
arbitrary fixed wave still passes all fixed jet tests and the new
condition. The two-factor probe responsible for the earlier nonzero
residue fails the condition at **every** configuration. The theorem
`escape` gives a fixed component, a fixed diagonal point and a positive
oscillation persisting arbitrarily close to that point at arbitrarily
late indices.

This is a sufficient condition on sequences. It supplies neither a
physical reason to impose the condition nor an operator closure in a
Hilbert norm. The conclusions concern polynomial limits in this ordering.
They leave solutions outside the polynomial domain open.
