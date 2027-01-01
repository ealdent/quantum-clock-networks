# Neutral localization at every label

Import `TorusChargeEscape` and open
`ADM.Quantum.AntiWick.Infinite.Packet`.

`exists_localized α` gives a single family of exact neutral states localized
at **any** label α. In particular, localization does not imply `Balanced α`.
Here localization means unit norm at positive h and the simultaneous
small-h control of invariant tests in `Localized.control`.

`exists_escape_packet α` gives finite occupation support at every h.
For nonzero α the family is orthogonal to the vacuum at every h.
For α = 0 the construction uses the vacuum itself (`Escape.vacuum_endpoint`).
If α is square-summable, `exists_endpoint_packet α ha` gives these same
properties and the exact hard cap
$$
  \psi_h(\mu)\ne 0 \quad\Longrightarrow\quad
  h |\mu| \le P(\alpha) = \sum_i |\alpha_i|^2 .
$$
One threshold works for all occupations μ and all sufficiently small
positive h. The finite support can vary with h.

For a direct counterexample, import `TorusChargeEscapeWitness`.
`Escape.oneWave j` puts amplitude one on just the positive sign of the
first polarization at the unit axis $e_j$. Its paired charge sums to one in
direction j (`Escape.oneWave_charge`). The theorem `unbalanced_endpoint j`
proves failure of balance together with localization, vacuum orthogonality,
finite occupation support and the cap $h|\mu|\le 1$.

## Why the charge can escape

Fix a finite set R of signed modes and let $d_j$ be its net charge in
coordinate j. At a sufficiently high integer frequency $H=K+1$, both
signs of the first polarization at $H e_j$ lie outside R. Use the sign
opposite $d_j$ with amplitude $\sqrt{|d_j|/H}$. This contributes exactly
$-d_j$ in coordinate j and zero in the others. The total added power is
$\sum_j |d_j|/H$. The proof chooses H **after** R and its amplitudes are
fixed, so the finite-section charges may grow without bound.
`Escape.repair` and `Escape.exists_extension` preserve every coordinate
on R and use at most three additional modes.

For a nonzero target, include a fixed nonzero coordinate in every section
and multiply the section by $r_n=1-1/(2(n+1))$. Its power drops from
$P_R$ to $r_n^2 P_R$. Spend strictly less than the difference on balance.
The resulting finite center stays nonzero with power below $P_R$, even
when R contains the whole support of α. As the sections exhaust the modes,
each coordinate converges to its target (`exists_balanced_approximation`).
For square-summable α the convergence also holds in the Hilbert norm
(`exists_balanced_l2`). Indeed, finite partial sums of
$\|\beta_n+\alpha\|_2^2$ eventually exceed any number below $4P(\alpha)$.
The bound $P(\beta_n)\le P(\alpha)$ and the parallelogram identity then
force $\|\beta_n-\alpha\|_2\to 0$.

At each finite center the strict power gap permits `exists_capped_packet`
with the fixed budget $P(\alpha)$ when α is square-summable. Otherwise
each center uses its own budget. `Escape.diagonal` takes a decreasing
countable neighborhood basis at α and selects a center in the interior
of each neighborhood. It applies `choose_level` to the conjunction of
the shrinking control tolerance and the occupation cap. This produces
one family through the full positive limit $h\downarrow 0$, with no
uniform threshold assumption across centers.

The mechanism relies on unbounded mode frequencies. A particle count
bound alone leaves the frequency-weighted charge uncontrolled. The
Hilbert norm convergence above concerns the classical centers. The
quantum conclusion uses the product neighborhoods in `Localized`.
