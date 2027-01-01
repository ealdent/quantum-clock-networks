# Unitary evolution with finite occupation cutoffs

Import `SplitUnit` and open `ADM.SplitWick.FiniteCut`. For each cutoff j, take a polynomial operator Aⱼ symmetric for the Fock Gram product, an arbitrary finite set Iⱼ of occupation patterns and a real shift eⱼ. Let J preserve the Gram product with dense range in a complete complex inner product space H.

`generates hJ hA I e` constructs a concrete family of strongly continuous unitary groups with the required generator on polynomial tests. Its type is

    Recovery.Generates J (fun j => compress (I j) (A j)) e
      (fun j => flow J (I j) (A j) (e j))

Use `exists_generates hJ hA I e` for the existential version.

## Construction

The map `proj I` discards monomials outside I and is a Gram-symmetric idempotent. The compression is Pᵢ A Pᵢ. By `compress_on` it acts exactly as A on any polynomial whose support and image support both lie in I. The compressed sequence remains symmetric by `symmetric`.

Write bₙ for the normalized occupation polynomial. The bounded operator B = `bounded J I A` acts on all of H by

    B x = ∑ₙ∈I ⟨J bₙ,x⟩ J(Pᵢ A Pᵢ bₙ).

This finite sum of continuous rank-one maps realizes the compression on the embedded polynomials. Its range lies in the selected sector, its rank is at most |I|, and it vanishes on the orthogonal complement. Self-adjointness follows from symmetry and density. The group `flow` is the bounded exponential exp(it(e id − B)), with norm derivative at zero equal to −i(B−e id)x for every x. The finite-rank statement applies to B before subtracting the scalar.

The construction works for any finite sets, including the empty set. Agreement of long products or limiting moments requires a separate choice of sets containing all required intermediate supports. No extension of the uncompressed operator is assumed or constructed.
