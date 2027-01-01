# Finite-rank local maps on smooth torus fields

[Contact.lean](Contact.lean) proves that a finite-rank real-linear map
\(T:V\to P\) vanishes when some iterate of \(\delta T=T u-v T\) is zero
and \(v\) has no nonzero invariant finite-dimensional subspace. Both
\(V\) and \(P\) may be infinite-dimensional. The proof needs no topology
on either module.

## Proof

Each commutator lands in \(\operatorname{im}T+v(\operatorname{im}T)\).
This preserves finite rank. When \(T u=v T\), its finite-dimensional
image is invariant and hence zero. Induction on the number of commutators
gives `Contact.vanish`. A witness of zero means \(T=0\) already.
Composition uses the product rule for the commutator and requires the
same action on the intermediate space.

For multiplication by \(\sin(x_0)\), fix a finite-dimensional invariant
space of smooth periodic scalar fields. At any point where one of its fields is
nonzero, evaluation restricts to a nonzero eigenvector of the dual action
with eigenvalue \(\sin(x_0)\). Mathlib's `Module.End.finite_hasEigenvalue`
bounds these values by the roots of the dual action's minimal polynomial.
Continuity keeps a nonzero field nonzero while coordinate zero varies in a
neighborhood. Sine has infinite image there. Otherwise, deleting its value
at the center from the finite image leaves a closed set, so continuity
forces sine to be locally constant. Its first and second derivatives would
both vanish, contradicting \(\sin^2+\cos^2=1\). This includes extrema.

Projecting each invariant space to scalar components proves the result for
any index type \(J\), and for every injective real-linear field representation
intertwining \(v\) with pointwise multiplication by \(\sin(x_0)\).

## Using the results

* `Contact.vanish hv hl hf` takes `NoModes v`, `Local u v T`, then
  `FiniteRange T`. For the full field space use `Contact.vanish_fields hl hf`.
* For an embedding `e : P →ₗ[ℝ] (J → TorusSpace.R)` use
  `Contact.noModes_of_embedding e he h`. Here `he` proves injectivity and
  `h` proves `∀ y j, e (v y) j = TorusSpace.sn 0 * e y j`.
* `Contact.delta_d` identifies the commutator of a coordinate derivative
  with a multiplier as multiplication by the derivative of its coefficient.
  `Contact.Local.differential` covers finite sums of arbitrary smooth
  coefficients times ordered lists of derivatives. The empty list is
  the identity. The first index gives the outermost derivative.
* `Contact.Local.of_components` and `Contact.Local.of_embedding` assemble
  a finite tuple of local component maps. Finiteness here ensures a common
  commutator order. `Contact.noModes_fields` and `Contact.noModes_of_embedding`
  allow arbitrary index types, as does `Contact.Local.of_injective` when the
  whole embedded map already has a common order.

The condition `Local` tests one pair of actions. It suffices to prove that the
finite-rank and local parts of a decomposition intersect only at zero. The
argument does not characterize all differential operators or establish the
locality of any particular physical Hessian. Such applications must supply
the intertwining and locality proofs.

## Reproduction

The only project module imported directly is `PeriodicSpace`. The additional
cached library import is `Mathlib.LinearAlgebra.Eigenspace.Minpoly`. The
[manifest](manifest.json) gives the module path, hashes and audit counts.
From the assigned scratch directory run

```sh
source ../env.sh
lean --trust=0 -DwarningAsError=true -o Contact.olean Contact.lean
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --trust=0 -DwarningAsError=true --stdin < Contact-examples.lean.txt
lean --trust=0 -DwarningAsError=true --stdin < ../gravity/DistinctPoints.lean
```

The seven [examples](Contact-examples.lean.txt) include finite tensor
components, infinite and empty component sets, variable derivative order,
and a derivative composed with multiplication and another derivative.
The last command checks the existing downstream consumer using its cached
dependencies. It writes no object into the consumer's directory.
