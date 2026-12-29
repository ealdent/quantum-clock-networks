# What does the spectrum of the constraint decide?

24 December 2026 · Research notes · Unreviewed, with Lean checks

**The spectrum decides whether a clock without interaction can exist. It does not decide which clock.** With the clock's spectrum also given and finite, the system's spectrum follows. With neither a dial nor a clock spectrum, one constraint and one stationary vector describe a system that oscillates and a system that does nothing.

Part of [Which part of a quantum clock fixes the history?](../README.md)

## Results

| Statement | Lean |
|---|---|
| Energies $e_{ij}$ labelled by pairs are $a_i+b_j$ exactly when $e_{ij}+e_{i'j'}=e_{ij'}+e_{i'j}$ for all labels. | [Sumset](Sumset.lean) `additive_iff` |
| The two parts are fixed up to moving one constant between them. | `unique` |
| Four energies in increasing order come from a two-level clock and a two-level system exactly when the outer two and the inner two have the same sum. | `four`, `sorted` |
| A two-dimensional physical space with different clock levels exists exactly when $e_1=e_2$, $e_0+e_3=2e_1$ and $e_0\neq e_1$. | `four_moving` |
| If two systems give the same total spectrum with the same nonempty finite clock spectrum, they have the same spectrum. | [Cancellation](Cancellation.lean) `law` |
| $\{0,1\}+\{0,2,4\}=\{0,3\}+\{0,1,2\}=\{0,\dots,5\}$. | `two_ways` |
| A change of description that commutes with the constraint keeps physical vectors physical. | [Commutant](Commutant.lean) `stays` |
| For the constraint with energies $0,-1,1,0$ there is an orthogonal matrix that commutes with it, carries $\tfrac35|00\rangle+\tfrac45|11\rangle$ to $|00\rangle$, and is not a product of a clock part and a system part. | `commutes`, `orthogonal`, `freezes`, `not_local` |

Spectra are multisets of real numbers. The double division of six levels is checked over the integers.

## Reading

The last line is the plainest form of the problem. In $\tfrac35|00\rangle+\tfrac45|11\rangle$ the system observable $X$ has conditional value $24/25$ at clock reading $+$ and $-24/25$ at reading $-$. In $|00\rangle$ it is zero at both. The same constraint has both as solutions and a symmetry of the constraint exchanges them. That symmetry moves the boundary between clock and system. Albrecht and Iglesias, [arXiv:0708.2743](https://arxiv.org/abs/0708.2743), and Stoica, [arXiv:2604.21805](https://arxiv.org/abs/2604.21805), give general forms of this freedom. Riakhovskiy, [Zenodo record 24421506](https://zenodo.org/records/24421506), has this example a month before this note: the same two levels for clock and system, a rotation of the two solutions that commutes with the constraint, and a history that runs "from full oscillation to no evolution at all". That note also counts the divisions such symmetries give, $(B-1)+\sum_e(\min(m_e,n_{-e})-1)$ real numbers for $B$ clock energies with multiplicities $m_e$ and $n_{-e}$, which is not done here. The [divisions](../divisions/README.md) note checks that count in Lean. Riakhovskiy's note was found afterwards by the [check of prior work](../prior/README.md#papers-that-cite-stoica). The first version of Stoica's paper also has a spectrum that splits into clock and system in more than one way, eight levels where `two_ways` has six, and notes that the total spectrum is the sum of the two and so limits them. Its second version states without proof that, with equal total and clock spectra, the spectra of the rest are equal in finite dimension. That is the cancellation law.

The cancellation law is the spectral side of the [uniqueness theorem](../rigidity/README.md). It needs a clock spectrum with a least element, which a finite clock has. For a clock with levels unbounded in both directions the argument has nowhere to start. If the readings of such a clock overlap, the questions it is asked fix the law ([questions](../questions/README.md)).

Counting parameters, spectra of the form $a_i+b_j$ with $N$ clock and $n$ system levels have $N+n-1$ free numbers out of $Nn$, so for a fixed labelling they fill a set of codimension $(N-1)(n-1)$. This count is not formalized.

## Checks

[check.py](check.py) tests the four-level criterion on all 330 ordered quadruples from eight values, the rectangle rule on all 729 two-by-three integer tables with entries below three, cancellation on 1,190 pairs of small multisets, and the example above in exact fractions.
