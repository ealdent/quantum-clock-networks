# A kinetic lower bound on the vacuum

Import `SplitFlatKin` in `ADM.Split.FlatPair`. Let M = count n and let K be the displaced, uniformly averaged kinetic operator applied to the vacuum, written `value n d kinetic`. For all real d, complex a and c, and all n, `kinetic_lower_weighted n d a c` gives

    ‖a K − c Ω‖ ≥ |a| d² √M.

The norm uses `Finite.embed`. For a = 1 use `kinetic_lower_all n d c`. The interfaces `kinetic_lower_scalar hn d c` and `kinetic_lower hn d` take hn proving 20 ≤ n to match the separated-packet estimates. `kinetic_vacuum` proves ⟨Ω,K⟩ = 0.

At each grid site, the probes use two orthogonal traceless diagonal directions A = (0,1,−1) and B = (−2,1,1). The centered coordinate square for direction u is Q(u)² − M(u·u)/2. The sum of three times the A square and one B square on Ω has norm 6M. Distinct sites are orthogonal. The double commutator with Q(u) + i P(u) extracts the centered square matrix element. Its real part sees the momentum and metric second derivatives. At the identity metric with zero momentum these equal 2(u·u)/M and zero for the kinetic symbol. Each combined probe therefore has real inner product −6M d² with K. Bessel's inequality gives the bound with coefficient one.

The calculation uses the full displaced Wick operator. It does not assume a small amplitude, drop higher degrees, or impose a mesh threshold. The bound estimates the kinetic term alone. Controlling cancellations with the curvature term requires a separate argument.
