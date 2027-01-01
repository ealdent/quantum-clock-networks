# Local metric readings with path-dependent unitary comparisons

Import `SliceHolonomy` and open `ADM.Slice.Holonomy`. All fibers are modelled on a complex Hilbert space \(E\). Each admissible surface \(A\) has its own readouts \(D_{A,x}=M(A,x).\mathrm{avg}\) on a compact history space.

## Assumptions and intrinsic conclusion

Write \(T(A,G)\) for the chosen unitary from \(G\) to \(A\). The only transport identities are \(T(A,A)=1\) and \(T(A,G)^{-1}=T(G,A)\). `Transport.Coherent` requires
\[
T(A,G)D_{G,y}(p)=D_{A,x}(p)T(A,G)
\quad\text{if } A x=G y,\quad p\in C(\Omega,\mathbb R).
\]
This includes coincidences at different labels. It makes no comparison of readings at different events. Compositions need not agree with the chosen direct transport. Loops whose edges all preserve one event already commute with its meter by coherence.

`Marks.intrinsic` uses a nonempty smooth compact family of frames, a periodic common patch, the class `EU F δ` of smooth equivariant spacelike lifts with a positive lower Lipschitz bound, \(h\ne0\), coherence, and the following local tests.

* `Marked` gives a separate invariant linear domain per site and incoming covector. It contains rays \(\theta_A(v)(G)=T(G,A)v\) and affine marks \(\mu(Gx-Ax)\theta_A(v)(G)\). A section vanishing at the base tends to zero in norm along admitted straight lines. At covector zero the same is required under small constant translations of a surface. `Radial.to_anchor` and `Radial.triangle` derive strong continuity of the relevant comparisons along those plots by subtracting a matching ray. No derivative of \(T\) is used. These domain conditions do restrict discontinuous choices of transport.
* `Principal` specifies only the action on vanishing inputs with a transported rank-one directional derivative \(p(\xi)v\). The two normal pulses use \(-ih\), the composed shift uses \(h^2\). `Marks.Exact` tests the difference of the commutator and the shift on the centered marks at their bases.
* `Paired` supplies two separated pulses with the principal rules on an invariant domain containing the product of two centered marks times a ray, with commutator zero at the base on these products. An ordinary first-order commutator suffices by `PairTest.closed_of_flat`. The two-site domain may differ from the one-site domains.
* `Marks.Central` concerns just the radial response of the pulse vanishing at the site. It has no condition on unitary loops.

The result is sharpness on the local algebra of continuous functions constant on fibers of the metric and the oriented normal at the tested jet, and commutation of any two such readings at torus-separated labels on the same \(A\). `Marks.site_limit` obtains the needed spatial continuity by evaluating the marked output and its radial correction separately. The nearby ripple construction preserves both events, so a *single* direct comparison moves both operators. `Marks.near_laws` and `Marks.near_commute` then give the signed reconstruction conditions in one fiber. No common anchor or loop centralizer enters these arguments.

## Zeroth-order term

Let \(K,L,R\) denote the plateau, zero-site and composed generators. Put \(Jv=(L\theta_A(v))(A)\), \(D=D_{A,x}\), \(N_\mu(\xi)=\mu(n_\xi)\). If the mixed normal derivative factors as \(p(\eta)u(\xi)\) and the spatial term is \(w(\xi)\), `Marked.bracket` computes on the centered test
\[
 ([K,L]-R)\Psi(A)
   =h^2\bigl(D(p)D(u)-D(w)\bigr)v-ih[D(N_\mu),J]v .
\]
The plateau correction drops out because the second pulse fixes the event. \(J\) is only required to be linear. A zero or scalar \(J\) suffices, as does commutation with the indicated normal operators. With this centrality, `Marks.exact_iff_sharp` gives equivalence of the marked equations and sharpness at all sites. With the marked equations instead, `Marks.central_iff` gives equivalence of centrality and that same sharpness. A general noncentral correction cannot simply be discarded.

## Comparing different surfaces

`Transport.Coherent.represents_iff` characterizes existence of one spacetime readout agreeing with *all specified transports to a fixed anchor* \(O\). For each shared event \(A x=G y\), all \(D_{A,x}(p)\) must commute with \(T(A,O)T(O,G)T(G,A)\). This is an exact obstruction to equality of transported representatives. It does not claim that any noncentral loop makes a particular pair fail to commute.

`cone` gives a geometry-dependent \(k>0\) around an admitted horizontal time \(b\). For \(|s-b|<k,\ |t-s|<k\,\mathrm{chord}(x,y)\), put \(A=\mathrm{horizontal}(s)\) and \(G=\mathrm{horizontal}(t)\). `ViaCone` constructs one admitted joint surface through both events with matching horizontal jets. `ViaCone.joint` extends commutation for these functions to **any** admitted \(B\) with \(B i=(s,x)\), \(B j=(t,y)\), even at other labels or different tangents. `ViaCone.anchored` gives the ordinary fixed-space cone assuming only the relevant loop conditions on matching horizontal jets and local readings.

For a quantitative bound, let \(R=D_{G,y}(g)\), \(X=T(O,A)D_{A,x}(f)T(A,O)\), \(Y=T(O,G)RT(G,O)\). Send only the second reading through \(G\to B\to A\to O\), with unitary \(V=T(O,A)T(A,B)T(B,G)\). Write \(J_G=T(G,O)V\) for the loop based at \(G\). Without **any** centrality of these loops,
\[
 \|[X,Y]\|\le 2\|X\|\|Y-VRV^{-1}\|
   =2\|X\|\|[R,J_G]\|.
\]
`ViaCone.detour_bound`, `Transport.disagreement`, and `ViaCone.loop_bound` give the inequality and exact norm identity. `ViaCone.loop_bound_symm` holds on the same cone with \(\|Y\|\) and the loop \(A\to B\to G\to O\to A\). For \(O=A\), `Transport.around_self` reduces the comparison to the triangle \(G\to B\to A\to G\).

These results are conditional on the stated action and domain data. They do not construct a connection, establish full path independence, or derive the marked and paired laws for arbitrary curved dynamics.

The [loop cost for the vacuum dynamics](SliceHolonomyCost.md) combines these inequalities with the [physical compression test](SliceReduction.md).
