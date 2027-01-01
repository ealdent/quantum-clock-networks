# Joint Gaussian moments of the normalized gravitational normals

Import `SplitJoint`. The theorems [joint_limit and joint_normal_limit](SplitJointLimit.lean) in `ADM.Split.Moment` apply to every fixed finite ordered list of smooth real lapses, including zero or repeated lapses. Write \(N\) for the grid side length and \(M=N^3\) for its number of sites. Let \(A_j(f)\) denote the cutoff normal divided by the [fluctuation scale](SplitMomentScale.lean) \(M^{9/2}/32\). For fixed occupation polynomials \(u,v\),

\[
\lim_{j\to\infty}
 \langle u,A_j(f_1)\cdots A_j(f_k)v\rangle
 = G(f_1,\ldots,f_k)\,\langle u,v\rangle.
\]

The [pairing formula](SplitJointGaussian.lean) gives \(G(\varnothing)=1\) and

\[
G(f,g_1,\ldots,g_r)
=\sum_{i=1}^r V\,\operatorname{avg}(f g_i)\,
 G(g_1,\ldots,\widehat{g_i},\ldots,g_r).
\]

Here \(V>0\) is the [one-site kinetic variance](SplitMomentVariance.lean). The hat omits one occurrence. A singleton has moment zero. Each pair contributes \(V\operatorname{avg}(fg)\), and every pairing contributes once. The resulting moments are those of a centered classical Gaussian family.

## How the proof handles order

1. [Expand the ordered products](SplitJointCompare.lean) with different lapse weights in each slot. Absorb the sampled values into the pointwise [cell comparison](SplitAllCell.md). The remaining constant-lapse [sum estimate](SplitTotalError.lean) gives an error bounded by \(D/N\) when replacing the full product by the commuting kinetic vacuum moment times \(\langle u,v\rangle\).
2. [Polarize](SplitJointPolarize.lean) the [single-lapse limit](SplitTotal.lean) for the commuting kinetic observables. For a symmetric separately additive function of \(k\) entries, take a signed sum of its diagonal values at sums of subsets of the entries. Terms missing any index cancel. The remaining permutations supply exactly \(k!\) copies of the desired value.
3. [Identify the scalar](SplitJointSite.lean). The pairing recursion is symmetric and additive, and agrees with the one-variable Gaussian moments on repeated entries. Thus polarization identifies the mixed limit. Symmetry is used at the kinetic comparison stage. The original cutoff factors stay in the specified order.

## What vanishes

Let \(L_j,R_j\) be any two fixed words in the normalized normals, evaluated at cutoff \(j\). Write \(B_j=L_j[A_j(f),A_j(g)]R_j\). The [matrix estimate](SplitJointLimit.lean) and [squared norm estimate](SplitJoint.lean) give

\[
 |\langle u,B_j v\rangle|\le D/N,\qquad
 \|B_jv\|^2\le D'/N.
\]

The same estimates hold for the difference of any two permutations of a fixed word. Moving an entire word across the inner product reverses its order. This reduces the squared norm to two differences of matrix elements. In every inner-product realization of the polynomial domain, these differences of product vectors converge to zero in norm.

Consequently no nonzero commutator survives at this scale on the stated tests. The unscaled constraint algebra and possible contributions at other scales remain open. The constants may depend on the words and test vectors. These results establish convergence of mixed moments and norm decay of the differences on fixed polynomial vectors. They do not assert operator-norm convergence, joint spectral convergence, or the existence of self-adjoint extensions.
