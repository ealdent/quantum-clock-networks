# From finite cells to the direct constraint representation

Import `SliceSampleLimit` and open `ADM.Slice.Sample`. Fix a symbolic test `ht`, any packet `ψ : Shift.H`, and a surface `A`. For a sequence of measurable finite tags and real representatives assume that \(b.p(r_n(\mathrm{tag}_n(\eta)))\to b.p(\eta)\) for each real history label \(\eta\).

The following lemmas give convergence in the `Shift.H` norm after evaluation at `A`. The finite input is `atom ht ψ (tag n) (hm n) (r n)`. The limit input is `(Direct.bundleCore b S).rep ⟨ht.tensor ψ, ht.in_core ψ⟩`.

* `gen_limit ht ψ tag hm r hc h hn hb A` treats the normal and shift generator.
* `gen_mul_limit ht ψ tag hm r hc h hn hb hn' hb' A` treats the ordered product. The rightmost pair acts first.
* `raised_limit ht ψ tag hm r hc h hn hb hn' hb' A` treats the independently sampled metric-dependent right-hand side with its factor \(i\hbar\).

`gen_tensor` and `gen_atom` identify both actions with the same symbolic derivative. Applying them twice reduces the product limit to `atom_limit`. The two exact commutator identities identify the raised limit by subtraction. This avoids any appeal to operator continuity of the unbounded generators.

For an Einstein atlas and `g n : Mesh.Grid (2*T) (δ n)` use `tag n := (g n).sample`, `hm n := (g n).sample_measurable`, `r n := (g n).value` and `hc := atlas_grid_limit b q hT g hδ`, with `hδ` convergence of the widths to zero. `atlas_grid_error` bounds the parameter error by the width uniformly over all real histories, including the clipped tails. `uniform_grid_limit` specializes this to `Mesh.uniform` for any sequence of positive widths tending to zero.

These are pointwise-in-surface norm limits for the direct, uncompressed representation. They give no operator-norm estimate, rate uniform over symbolic tests, or result about compressed effects.
