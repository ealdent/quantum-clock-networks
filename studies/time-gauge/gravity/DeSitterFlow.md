# De Sitter evolution of the tensor oscillator

All theorems live in `ADM.Quantum.HJ.Flow.DeSitter`. Use `import DeSitterFlow`.

## Scope

`axis_input` specializes the ADM second variation for the existing polarized axis modes. Starting with that quadratic oscillator at positive frequency k, the following results are exact, for either sign of H and all finite real times. The three-dimensional calculation uses the same frequency law on each nonzero torus mode. The [lattice calculation](LatticeTT.md) derives this coefficient from the actual ADM symbol for every nonzero wavevector. The [regularity test](REGULAR-END.md) selects the state per mode. Nonlinear reduction remains a separate question.

## Evolution and canonical choice

Write H = −c/4, a = exp(Ht), dη/dt = 1/a and u = Ha/k. In a unit oscillator plane rotate the initial columns by kη to obtain C,D. Then x = (C−uD)/a and p = akD/2. The Lean proofs verify Hamilton’s equations for p²/a³ + ak²x²/4, existence, uniqueness and the two-time transfer of arbitrary data. For y = ax and r = p/a + Hay/2, the conformal equations are y′ = 2r and 2r′ = −(k²−2H²a²)y.

For a fixed real multiple d of the momentum correction the matrix taking C,D to y,2r_d/k is

    [ 1    −u     ]
    [ du   1−du²  ]

Its antilinear norm is |u|√((1−d)²+d²u²)/2. `corrected_bound` gives a two-time bound by a constant over k² for d=1. The lattice includes two polarizations. Signed momenta count the sine and cosine quadratures of each ± pair once. `fourth_sum` bounds the full sum by a product of p-series. On the positive octant alone, `box_sum` bounds the partial sum of 1/k² from below by N/3. The phase-independent inequality `transform_lower` therefore excludes every d ≠ 1 at distinct times when H ≠ 0. `fixedRaw_iff` also excludes x with any fixed positive normalization of p, using one axis and its doubled modes.

## Quantum statements

The countable Weyl product and its implementation criterion are reused from the Gowdy library. The new transfer matrices, degeneracies and dynamics are those of the tensor oscillators. `implementable_iff` tests all unitaries covariant on local Weyl operators. `evolution` is a specific choice of phases with exact composition, joint strong continuity and a unit vacuum carried to the next vacuum. It is unique up to phase at each pair of endpoints.

`clock_covariance` computes the product vacuum’s local Weyl expectation as exp(−M/2), where M is the actual integrated squared norm of (A x+B p)ψ for the reference Schrödinger solution of HJClock. The physical quadrature labels depend on the geometry. Independently, three fixed Weyl expectations in the corrected variables at one k recover u² and u³ through logarithms. Their ratio gives signed Ha/k. `agrees_with_volume` uses a calibrated nonzero H to recover the original volume time. `phase_iff` proves the exact ambiguity across branches. Two state rays coincide precisely when the signed products Ha agree.

For two states with signed products X,Y, the squared relative mixing at k is (X²−Y²)²/(4k⁴) + (X−Y)²(XY)²/(4k⁶). Their overlap modulus is exp(−L), with L the convergent sum of log(1 + squared relative mixing)/4. `Test.clock_error` bounds the sum of the conditional error probabilities of any binary effect below by the positive number 1−√(1−exp(−2L)). Fixed expectation values thus give an ensemble reading. A single copy has irreducible ambiguity. The measurements here are kinematical. The residual translation condition is a separate restriction.
