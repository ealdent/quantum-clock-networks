# Exact finite coherent jets

Import `CoherentTaylor` and open `ADM.Quantum.Bargmann`. The mode type has
`[Fintype ι] [DecidableEq ι]`. The real coordinate `s` stays fixed. All
derivatives act on the complex phase coordinates.

## Reconstruction

`mono μ z = (μ.map z).prod` and `coherentCoeff μ z = mono μ z / weight μ`.
The kernel `coherentForm E A` sums
`conj (coherentCoeff μ x.2) * A μ ν * coherentCoeff ν x.2` over `E × E`.

- `jet_coherentTaylor hE hw hf` gives the expanded double sum for
  `A = entry f s`. Its arguments are
  `hE : ∀ μ : Multiset ι, μ.card ≤ n → μ ∈ E`, `hw : w.length ≤ n` and
  `hf : ContDiffAt ℝ ∞ f (origin s)`.
- `jet_coherentTaylor_fin hE hw hf` uses `coherentForm` and only requires
  `hf : ContDiffAt ℝ w.length f (origin s)`.
- `jet_coherentForm_entry_fin E w hf` needs the same finite regularity and
  works for arbitrary finite `E`. It gives the original jet when both
  `wordOcc true w` and `wordOcc false w` belong to `E`, and zero otherwise.
  `jet_coherentForm_entry_of_mem hμ hν hf` specializes the retained case for
  a smooth germ. `jet_coherentForm_entry_labels f s hμ hν` needs no regularity
  for the defining order `labels μ ν`.

## Coefficients and uniqueness

`D_monoPair` removes one occurrence from the selected side, with its count
as multiplier. `jet_monoPair` evaluates to zero unless the two multisets
match. At a match it gives `weight μ ^ 2 * weight ν ^ 2`, the product of
all multiplicity factorials. After normalization, `jet_coherentForm` selects
one weighted entry. `entry_coherentForm E A s μ ν` recovers `A μ ν` on
the block and zero elsewhere.

`coherentTaylor_iff hE hf` characterizes agreement through total order `n`
for `hf : ContDiffAt ℝ n f (origin s)`. It fixes precisely the entries with
`μ.card + ν.card ≤ n` in the retained block. Higher total degrees remain free.
`coherentForm_germ_eq_iff s` characterizes equality of two coherent germs
by equality on the entire retained block.

These are finite identities at the origin. They require no convergence
assumption and make no assertion of equality with a general target away
from the origin.
