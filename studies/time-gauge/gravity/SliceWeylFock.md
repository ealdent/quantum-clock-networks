# Massless tidal fields and their translation constraint

Import `SliceWeylFock` and open `ADM.Slice.Tidal.Fock`.

## The operator statement

A label consists of a signed spatial momentum in ℤ³ and one of two polarizations. The field of any square-summable complex packet $a$ is the sum of creation with coefficient $a$ and annihilation with its complex conjugate. The common dense invariant domain contains **all** vectors with bounded particle count. Each such vector may have infinite momentum support. Products and commutators below are operator identities on this domain.

With the inner product linear on the right, the vacuum two-point function and commutator are

$$
  \langle 0|\Phi(a)\Phi(b)|0\rangle=\sum_k\overline{a_k}b_k,\qquad
  [\Phi(a),\Phi(b)]=2i\,\operatorname{Im}\sum_k\overline{a_k}b_k\ I.
$$

Indices $k$ in this formula include polarization. Both series converge absolutely. In `SliceWeylFockBase`, `field_comm` takes a `HasSum` of the skew overlap. `commute_iff` and `commute_iff_real` give both directions. `field_sym` gives symmetry, and `vacuum_coeff` in `SliceWeylFockVacuum` recovers every packet coefficient. These proofs use `WaveSharp.Particles` with an opaque bijection solely for enumeration.

## Removing homogeneous slots

The full indexing set includes two zero-frequency slots. Restricting to the closed subspace `Space` removes both. Packets with $a(0,i)=0$ preserve this subspace on its dense domain `Core`. The operator `radiation` has the same symmetry, CCR and vacuum two-point function, proved by `radiation_sym`, `radiation_comm` and `radiation_two_point`. The theorem `radiation_form` gives the exact skew difference of inner products even for neutral external vectors.

In the state convention the frequency is $|k|$ and evolution acts on each occupation by the phase of minus the sum of frequencies times elapsed time. `law` and `flow_law` give strongly continuous unitary groups before and after removing the zero modes. `lower_energy` and `flow_lower` prove nonnegative energy on their full strong derivative domains. After removal, `gap` bounds the energy of a vector orthogonal to the vacuum below by its squared norm, in the $2π$-periodic units. In the Heisenberg convention the packet acquires the factor $\exp(i(|k|t+k\cdot x))$, as proved by `field_shift` and `radiation_shift`. Spatial translations are periodic and continuous. Neither an interacting Hamiltonian nor self-adjointness of the unbounded smeared fields is used.

## Relation to the reduced torus labels

`signed` identifies the nonzero two-polarization labels with the existing torus wave labels `LatticeCharge.Site × Bool`. The sign `true` is the forward ray. The Hilbert equivalence `tower` identifies the entire radiative space with their occupation Fock space, with explicit frequency and charge formulas. `toAmbient` embeds it into the full torus Fock space with all five homogeneous shears in their vacuum. It takes the vacuum to the actual torus vacuum. By `ambient_neutral_iff`, its image is translation neutral exactly when the radiative state is fixed by every spatial translation.

This identification is kinematic. A single nonzero radiative field takes the vacuum out of the neutral subspace (`leaves_neutral`). Its matrix elements between any two neutral vectors on the core vanish (`neutral_matrix_zero`). Thus inserting a neutral projection **between** two fields can erase their commutator, whereas testing their ordered products on neutral external states retains the full CCR. The free radiative fields do not by themselves define individual gauge-invariant detectors or the nonlinear reduced evolution.
