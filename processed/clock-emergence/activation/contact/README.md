# Can local controls pick an origin?

**A stationary quantum system can distinguish one side of every link without a starting state, a traversal or an external pulse.** Requiring a coherent switch to be freely mixed at one endpoint of each link forces the links to agree on a single origin. Every vertex can play that role. If neither endpoint is chosen, a weaker local rule permits coherent sums of all these possibilities. The possible origins overlap. Treating them as perfectly distinguishable classical histories gives incorrect predictions.

The main test concerns the weaker law. A device controlling the switches, even coherently at each clock position, can do **nothing** to its full solution space if it has to preserve that space on all inputs. For the original three positions the conclusion holds even if the device controls the entire clock and can relocate its amplitudes. There are exact counterexamples on larger graphs. See [physical access](Access.md) for the dividing line, [readout](Readout.md) for what a measurement can select, and [the overview](../README.md) for other models.

These are conditional theorems about zero energy. Stationary excited states and arbitrary mixtures commuting with a Hamiltonian are a larger class.

## 1. Variables and local law

Let a connected simple undirected graph have $n$ vertices and $m$ links. Tensor its position space with $m$ two-state switches and one shared two-level system $S$, the carrier. Write $\psi_v(x)$ for a carrier vector at vertex $v$ with switch word $x\in\{0,1\}^m$. No times are assigned. We use uniform weights unless specified. Positive weights $\pi_v$ summing to one are allowed by replacing $\psi_v$ below with the physical amplitude divided by $\sqrt{\pi_v}$.

For each link $e=uv$ choose a notation for its ends and a traceless two-by-two unitary $U_{vu}=i\,\mathbf n_e\cdot\boldsymbol\sigma$, using the Pauli matrices and a real unit vector. The reverse convention has $U_{uv}=U_{vu}^\dagger$. Impose
$$
\psi_v(x)=U_{vu}^{x_e}\psi_u(x). \tag{1}
$$
Add squared norms of the residuals to the energy. An energy term sees the two clock positions on its own link, its switch, and the carrier. We supply the allowed graph, the position basis, the meaning of each switch, and these controlled carrier couplings. In particular the carrier interaction in (1) is assumed. The [pairwise dial example](../trigger/README.md) replaces a direct controlled gate by two different couplings.

Write $X_e$ for exchanging the two switch symbols. With all other symbols held fixed, $\Delta_e$ denotes the vector at 1 minus the vector at 0. Consider two further local laws, always using positive coefficients.

- **Specified contact.** At one endpoint $a_e$ of each link add a penalty for the negative eigenvalue of $X_e$ at that position. Its null equation is $\Delta_e\psi_{a_e}=0$. Call the other end $b_e$. The contact mixes the two switch settings with no carrier change there. The endpoint choice is an asymmetry. One can take the direct sum over all choices by placing a two-valued control register on each link. In this variant those registers are conserved, including inadmissible patterns in the Hilbert space.
- **Unspecified contact.** Remove the endpoint choices and penalties. At each vertex $v$, for each pair of distinct incident links $e,f$, add the projector
$$
|v\rangle\langle v|\ \otimes\ \frac{I-X_e}{2}\frac{I-X_f}{2}.
\tag{2}
$$
Its null equation is $\Delta_e\Delta_f\psi_v=0$. The two switches cannot both give a minus sign in the exchange basis there. This is a local restriction on joint coherence. It is an added physical assumption with a preferred switch basis. It does not say which link, if any, should give a minus sign. For $n\ge3$ on a connected graph (2) contains off-diagonal matrix elements in every individual switch, so settings are not merely conserved programs. A term in (2) touches the clock and two switches.

No equation imposes that an observer prepares, applies or resets a device. Locality here concerns the specified registers and neighboring configurations. It is not spatial locality in a reconstructed spacetime.

## 2. Specified contacts force a common origin

Assume incident axes are nonparallel, including exclusion of antiparallel axes. For any nonzero zero-energy state of the first law, the graph is a tree. Directing each edge from $a_e$ to $b_e$ gives the outward orientation from one vertex $r$. Conversely every such orientation works, with a two-dimensional space of solutions per choice.

**Proof.** If a slice vanishes then every position in its setting vanishes by (1). The contacts then force the same conclusion on each neighboring setting, hence on all settings. At all switches off there is therefore a common nonzero vector $\phi$. With only one switch on, its edge cannot have a bypass. A bypass would force the same vector at both ends, but $U_{vu}$ has eigenvalues $\pm i$. So all edges are bridges.

If two links $e,f$ end at the same $b$, the contact and (1) give two expressions there with both switches on, $U_eU_f\phi$ and $U_fU_e\phi$, writing both rotations toward $b$. Their difference is a nonzero scalar times $(\mathbf n_e\times\mathbf n_f)\cdot\boldsymbol\sigma\,\phi$. The matrix has zero kernel. Thus at most one link ends at each vertex. A tree has $n-1$ links, so exactly one vertex has no incoming link. Every link points away from that vertex.

Let $T_{v\leftarrow r,x}$ denote the product of the controlled link matrices on the unique simple path, with the matrix touching $r$ on the right. The empty product is the identity. All normalized solutions have physical amplitudes
$$
(W_r\phi)_{v,x}=\sqrt{\pi_v/2^m}\,T_{v\leftarrow r,x}\phi,\qquad\|\phi\|=1. \tag{3}
$$
Indeed the path to each $a_e$ omits $e$, so (3) satisfies the contact. Conversely changing $x_e$ cannot change the amplitude at $r$, since the change leaves the amplitude at $a_e$ fixed and every link back to $r$ ignores $e$. Thus (1) fixes all amplitudes from a single free vector. This proves completeness. With endpoint registers the whole kernel has dimension $2n$ on a tree.

In (3), holding every other setting fixed, the conditional carrier map is unchanged on the entire component containing $r$ when $e$ is flipped, and differs by a traceless rotation on the other component. A reference entangled with the carrier distinguishes the two latter maps perfectly because their relative trace is zero. The supports of these *conditional differences* are nested or disjoint. Their inclusions give a branching order. This is an operational asymmetry between two sides. The comparison still concerns conditioned data.

Noncommutativity and coherent phases matter. Parallel axes can allow two incoming links. Permitting setting-dependent phases in the contact equality also changes the result, as in the [two-switch counterexample](../support/README.md). The theorem does not infer a temporal direction from an undirected graph by itself.

## 3. Unspecified contacts give a quantum space of alternatives

Under the incident-axis assumption the second law also has no nonzero zero-energy state on a graph containing a cycle. On every tree the full kernel is
$$
\boxed{\mathcal K=\left\{\sum_{r}W_r\phi_r\;:\;\phi_r\in\mathbb C^2\right\},\qquad
\dim\mathcal K=2n.} \tag{4}
$$
The sum is direct as vector spaces. It is generally **not orthogonal**. On a tree (4) needs only invertibility of $I-U_e$, including the reverse convention. Even parallel axes work there.

**Cycle proof.** Pick two adjacent cycle edges $e,f$ meeting at $v$ and freeze every other switch. A nonzero amplitude requires that the product around the cycle fix a vector. These products are unitary with determinant one, so that product must be the identity. The two adjacent factors, with appropriate inverse conventions, give four distinct matrices $I,A,B,AB$. Nonparallel axes ensure distinctness. The remaining fixed product can close at most one of these four choices. Three corners therefore vanish. The mixed difference at $v$ forces the last to vanish too. Transport gives zero everywhere. This rules out an exact zero, not the existence of lowest-energy vectors at positive energy.

**Tree proof.** In (3) at each vertex at most one incident switch occurs in the path, so the pair test holds. For the converse, remove a leaf $\ell$ on link $e$ with neighbor $v$. Work in amplitudes divided by $\sqrt{\pi_v}$, dropping common constants. Write $g_w=\Delta_e\psi_w$ on the remaining tree. It obeys the remaining link relations and pair tests because those equations ignore $x_e$. At $v$ the vector $g_v$ is independent of all other incident bits by (2).

In fact $g_v$ is independent of **all** remaining bits. Suppose independence has reached the link $f$ from $u$ to $w$ on a path away from $v$, so $g_u$ is independent of $x_f$. At $w$, for any next link $h$,
$$
0=\Delta_h\Delta_f g_w=(U_{wu}-I)\Delta_h g_u .
$$
Hence $g_u$ is independent of $x_h$ as well. The product between $v$ and $u$ is invertible and omits $h$. This gives independence at $v$ and advances the induction. The dependence of $g_u$ on earlier path bits is harmless.

The contribution rooted at $\ell$ has difference $(U_{v\ell}-I)\phi_\ell$ at $v$, so a unique $\phi_\ell$ removes $g_v$. In the remainder $e$ has disappeared everywhere on the smaller tree. The omitted leaf is fixed by (1). Repeat down to a single vertex. This proves spanning and uniqueness together.

**Why these particular roots?** An exact contact test at an endpoint is a measurable support condition in the exchange basis. Among vectors of (4) requiring at least one such exact endpoint per link gives precisely the union of the $W_r$ spaces by §2. A generic superposition in (4) has no such interpretation. For adjacent $r,s$, subtract $W_s\phi$ from $W_r\phi$. Every component with their link off cancels. The difference is nonzero and pins that switch on. Thus a fair switch in every sharp-origin solution can be certain in a legitimate superposition. Neither the law nor its symmetry chooses an ensemble of origins.

## 4. Limits and checks

This construction changes the [previous stationary model](../../intervention/graph/README.md) by making switch coherence enter the constraint. The controlled transport framework has precedent in [Bausch and Crosson](https://doi.org/10.22331/q-2018-09-19-94). [Baumann and Lock](https://arxiv.org/abs/2603.08845) discuss incorporating operations into relational constraints. No priority claim is made here.

[Root.lean](Root.lean) checks the specified-contact argument at the level of arbitrary carrier types, given the movement and commutator tests on the common vector. It derives separating cuts, a height, a unique source, reachability, uniqueness and a converse construction. [Rigidity.lean](Rigidity.lean) checks the cycle elimination, the leaf difference step and several reductions in the following notes. The full graph induction, Hilbert-space arguments and physical interpretation are written proofs. [check.py](check.py) checks small graphs, commuting controls, the three-position example and exact rank certificates described in [Access.md](Access.md).
