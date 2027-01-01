# Independent frames in a single constraint algebra

All names are in `ADM.Slice.Multi`. Compile `SliceMultiBase`, `SliceMulti`, `SliceMultiProbe` and `SliceMultiWitness` in that order.

## Common domain and action

For any finite family `F : ι → Frame` and base index `i₀ : ι`, `common F` is the open intersection of the spacelike jet domains. Each `chart F i` uses exactly this domain and retains the original metric, unit normal and inverse induced metric. The index only names the patch. `same` identifies the test spaces. No ambient path, interpolation or connectedness condition relates the frames.

On `domain (chart F i₀) S E` let \(G_i\) denote the ordinary deformation generator at frame \(i\). For any fixed bounded linear fiber coefficients \(P_i\), `gen F i₀ P h hn hb` is \(\sum_i P_iG_i\). `raised F i₀ P h hn hb hm hc` independently constructs each geometric bracket with its own metric-dependent shift and factor \(i\hbar\). `gen_mul_apply` retains the actual coefficient order \(P_iP_j\).

If \(P_iP_j=\delta_{ij}P_i\), `hypersurface` proves the off-shell bracket identity as an equality of operators on **every** test section. `select` proves \(P_iG\Psi=G_iP_i\Psi\). Neither self-adjointness nor a resolution of the identity is needed for these algebraic conclusions. A probabilistic sector interpretation needs the relevant additional measurement assumptions.

## Binary converse

For the weights \(Q,1-Q\) on `false,true`, `projective` applies when \(Q^2=Q\). For arbitrary \(Q\), `factor` gives
\[
 [G,G']-\mathrm{raised}
 =-\mathrm{post}(Q-Q^2)[G_0-G_1,G'_0-G'_1].
\]
`anomaly_probe` evaluates this identity on the centered coordinate tests of `Sample.Binary`. If \(\hbar\ne0\), \(Q-Q^2\ne0\), and the ambient metrics differ at a shared admissible jet's event, `metric_failure` finds a failed bracket for the unit lapse paired with one of \(2+\sin x_i\), at zero shifts, on the single site \(\{0\}\). `metric_witness` provides immersion germs arbitrarily near the chosen slope with the event fixed. This uses the slope rigidity proof in `SliceBinaryGenRigidity`.

The common patch can be empty. An application must supply an admissible jet and metric contrast to infer failure. The results concern embedding tests and do not assert that arbitrary superpositions solve the Einstein equations.
