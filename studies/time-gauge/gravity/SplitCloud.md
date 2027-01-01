# Local estimates for normalized Wick words

Import `SplitCloud` and open `ADM.Split.Cloud`. Fix finite occupation polynomials u and v on the common Fourier space. The estimates below hold at **every cutoff**. Their constants may depend on u, v, the maximum word length d and the maximum number of factors k. They are uniform over the lattice sites, component labels, and choice of quadratures. The component type needs decidable equality and can be infinite.

## Normalization

At cutoff j, let n = 2(j+10)+1 be the side length and t = √(n³/2) the site amplitude. [SplitCloudScale](SplitCloudScale.lean) divides both lattice quadratures by t. The family `S j κ` has ordered two-point function `Grid.C 1`. Its entries have magnitude at most one and vanish between different sites. Each normalized Wick word W(l) is exactly t to the power −|l| times the original word. The rescaling respects all subtractions in the recursion because each contraction deletes two letters.

## Estimates

Write W(L) for the product in list order of the normalized words in L. Let V(L) be the corresponding vacuum matrix element of the unit-amplitude site family `Grid.family`. The two families have the same ordered contractions.

| Lean theorem | Matrix element estimate |
| --- | --- |
| [word_bound](SplitCloudWord.lean) | For a single word l of length at most d, the absolute value of ⟨u,W(l)v⟩ is at most C divided by t raised to the length of l. |
| [ordered_bound](SplitCloudOrdered.lean) | For up to k words of length at most d, the absolute value of ⟨u,W(L)v⟩ is at most C. |
| [isolated_bound](SplitCloudOrdered.lean) | If l has no site in common with any of up to k other words, the whole product has the single-word bound for l, wherever it occurs. |
| [ordered_vacuum](SplitCloud.lean) | For up to k words of length at most d, ⟨u,W(L)v⟩ differs from V(L) ⟨u,v⟩ by at most C/t. |
| [pair_vacuum](SplitCloud.lean) | The two-word case uses the ordinary operator product on both sides, including coincident labels and either order of Q and P. |

The scalar V(L) can depend on the coincidences among the chosen labels and therefore can vary with j. The error tends to zero uniformly. The scalar is bounded by `cost (k*d) k`, which counts matching choices conservatively.

## Why the bounds are uniform

For a single word the first letter splits into a creation term and an annihilation term. Moving the creation to the bra leaves a polynomial derivative on either u or v. Both derivatives vanish outside the union of their finite variable sets. Each real tensor Hartley sample has magnitude at most eight. Induction on d therefore gives a cutoff-independent bound before rescaling.

[Ordered comparison](SplitCloudCompare.lean) merges successive words by the exact partial-matching formula. An expansion step on a list with at most N letters has at most N+1 choices, each with coefficient of magnitude at most one. Both representations follow the same recursion. A completely contracted term gives the vacuum scalar times the external inner product. Any remaining nonempty word contributes at most C/t. A spatially isolated factor commutes past earlier factors and cannot contract with any other word, so every one of its inverse amplitudes survives.

These are estimates for fixed polynomial test states and bounded numbers of words. Growing sums of products and input states varying with the cutoff require further arguments.
