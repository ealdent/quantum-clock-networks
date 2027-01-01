# Compact approximation on the neutral radiative carrier

Import `TorusCanonicalEncode` and open `ADM.Quantum.Osgood.Quadratic.Canonical`.

`waveBasis` transports the complete occupation basis through `Fock.tower`. A signed wave label consists of a forward nonzero wavevector, polarization and sign. The identification `Fock.signed` covers all nonzero momenta and both polarizations. The empty multiset is the vacuum. It is included even though there is no zero-momentum one-particle mode.

For a reserve `J : Reserve E` with `E : Fock.Lift.Scheme`, size R and finite label set L, `carrierSites J R L` contains every wave pair occupied by a selected label or its compensating carriers. `occupation_injective` follows from the reserve injection and both slot injections. `carrierOp J R L B` is a bounded operation on the entire neutral space. It and its adjoint have this finite support, the adjoint agrees with encoding the adjoint, and its norm is at most ‖B‖.

Write V for `J.physical R`, P for the encoded operator and Q for `carrierCut L`. On the selected input subspace, `carrierOp_cut` gives P V Q = V Q B Q. On arbitrary radiative inputs, `carrierOp_error` gives

    ‖P V x − V B x‖ ≤ 2 ‖B‖ ‖Q x − x‖ + ‖Q B x − B x‖.

Unselected states may still have spectators, so the exact identity only uses selected inputs. Both tails vanish uniformly on compact subsets of the source space. The theorem `carrierOp_compact` supplies a single finite-label threshold for all reserves and sizes, and even for all uniformly bounded operations with inputs and outputs in prescribed compact sets. `carrierOp_limit` specializes to one fixed operation. `carrierOp_family` covers uniformly bounded strongly continuous families over a compact parameter space. At fixed L, `carrierOp_continuous` gives operator-norm continuity in that parameter.

The selected **labels** are common to all reserves. The physical sites and the encoded operator depend on the reserve and size. This is a static approximation on compact input sets, with no claim of an operator-norm limit or dynamical transfer.
