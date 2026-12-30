# Which spatial cubic terms survive on the tensor vacuum?

Import `EinsteinCollinear` and open `ADM.Quantum.EinsteinVertex.Collinear`.
The result concerns the third coefficient of the integrated spatial
Einstein action in the project's exponential metric chart, on nonzero
torus TT modes. The scale and sign match `EinsteinVertex.sample_limit`.
The operator calculation uses the paired free vacuum and the position
readings of `TensorCubicQuadrature`.

## Before integration

Let v be a real direction, A, B, C symmetric transverse tensors and B, C
trace-free. Put M = |v|² ⟨A, BC⟩ with the real matrix pairing. In the
ordered kernel with derivative jets v⊗B, v⊗C, the inverse metric term is
M/2. Each of the two connection corrections is −M/4. The proof projects
the second connection onto v, obtaining −|v|²(AB+BA)/4, and uses the
symmetry of the matrix pairing. Thus `kernel_zero` holds before averaging
or adding the other five orderings. Independent real multipliers of each
derivative covector are allowed by `factor_zero`.

## Selection and exact finite packets

The mean of one sine times two cosines tests all four possible momentum
relations up to global sign. If two wavevectors lie on a line, any
resonant third lies there as well. Therefore `vertex_two` and `mixed_two`
give zero for arbitrary phases and nonzero TT modes whenever just two
wavevectors are parallel or antiparallel. In particular, first-chaos Wick
contractions vanish for every finite covariance supported on equal
unoriented rays, even if it mixes polarizations and sine and cosine
(`first_contraction`). Covariance support is an explicit hypothesis of that
abstract contraction statement.

For canonical forward rays, a nonzero term has a unique unordered pair
whose sum is the third momentum. The ordering induced by the arbitrary
enumeration e selects its unique representative. `ordered_covered` and
`vertex_ordered` work for any TT polarizations on those sites. For a
finite site set s, `cutoff e s` contains exactly the ordered triads whose
three sites are in s. All six permutations of each support occur in the
ordered spatial sum, producing one full mixed vertex with no extra factor.

`packet s u` allows independent real amplitudes Sₓ = u x 0 and Cₓ = u x 1
at every site x. For g = (a,b,d) in the cutoff, `triadValue` uses the
existing eight real coefficients, and `cubic_quadrature` gives

    cubic(packet) = ∑g V(g) (Cₐ Cᵦ C_d − Sₐ Sᵦ C_d + Sₐ Cᵦ S_d + Cₐ Sᵦ S_d).

`packet_limit` recovers this polynomial times exp(l) as the actual spatial
action coefficient at log scale l after subtraction of the quadratic
term. No statement about the full dynamical Hamiltonian is required.

## Physical Hilbert space and the instantaneous obstruction

After regrouping, only distinct-site position products remain. The
existing vacuum domain theorem `Triad.realized` applies to every such
triple. For arbitrary complex triad weights W, `response_eq` identifies
the sum of weighted `TensorCubic.forcing` vectors with the finite sum
of the opposite circular triples in `Burst.term`, with amplitudes

    B_g = W_g V(g) amplitude₃(g,c,t).

`response_limit_iff` states that along any exhaustive family of site
cutoffs, convergence to z in the ambient Hilbert space is equivalent to
square summability of B and z equal to the embedded `Burst.synth` vector.
This is also a criterion on the physical subspace. It applies directly
to fixed weights at one reading. A switched interaction needs the
separate time-integrated coefficients.

For W = 1 take the established 3–4–5 polarization family at dilation
N = n+1. Write a = exp(Ht) and D = (697/100)²/8. At any cutoff containing
its three sites, `instant_lower` proves

    ‖response‖² ≥ D N / (30 a⁶).

The bound uses the exact single-mode variance and holds for either sign
of H and for H = 0. Thus the instantaneous norm tends to infinity on all
exhaustive cutoffs. The response is orthogonal to the physical vacuum.
Subtracting a cutoff-dependent complex scalar times that vacuum adds the
scalar's modulus squared to the squared norm. Even an assignment of the
positive circular coefficients alone is incompatible with a physical
Hilbert vector (`instant_no_vector`). These statements concern the
specified spatial cubic and scalar subtractions. They do not rule out
time smearing, a different construction of composite observables, or
cancellations involving other parts of a dynamical theory. Homogeneous
modes are excluded throughout the lattice selection argument.
