# Scalar interactions in the weight-three-halves sector

The results use the ADM local algebra and its actual metric and scalar
variations. Equality of representatives means equality after integration
at **every** configuration.

## Why no extra smoothness hypothesis is needed

Every `Interaction` in this algebra has a local slope satisfying the
spatial and field chain rules. Varying the field by a constant unit scalar
recovers this slope. Commuting that variation with each spatial derivative
and each fixed field variation gives the two chain rules for the slope
itself. [ChernTopSmooth.lean](ChernTopSmooth.lean) packages the slope as a
new interaction and iterates the construction. The conclusion applies to
all interactions admitted by the existing interface, including the actual
$m^2\phi^2/2+c_4\phi^4/24$ potential. It makes no assertion that an
arbitrary function of a real variable belongs to the local algebra.

## Exact shift and contraction

Write $V_f[W]$ for the integrated local label $f\sqrt q\, W(\phi)$,
where $f$ is a fixed smooth periodic smearing. An element of `Top`
admits one such representative. [ChernTopBase.lean](ChernTopBase.lean)
gives its dilation eigenvalue $3/2$, the volume and scalar-potential
inclusions, and the real shift action
\[
 \delta_X V_f[W]=V_{-X(f)}[W].
\]
[ChernTop.lean](ChernTop.lean) computes the full symbol on that representative,
\[
 A_N\,dV_f[W]=\left(-\tfrac14 N f W\, q,\ \tfrac12 N f W'\right).
\]
The metric component is conformal at each point. Its trace-free part
vanishes, while the scalar component need not vanish. The resulting
symmetric kinetic contraction is
\[
 \Gamma_N(V_f[W],V_h[T])
 =V_{Nfh}\!\left[-\tfrac38 WT+\tfrac12 W'T'\right].
\]
Here $\Gamma_N$ is the real bilinear symbol, before the factor of two
in the kinetic product rule. These identities prove closure under
individual shifts and pair contractions. A sum with independent
smearings need not admit a single separated representative. Linear
combinations can be taken in the surrounding polynomial space.
