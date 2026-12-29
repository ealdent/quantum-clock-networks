# When is the split into clock and system unique?

24 December 2026 · Research notes · Unreviewed, with Lean checks

**On a finite dial whose readings are connected by matrix elements of the clock energy, a change of description that keeps the dial and keeps the clock free of interaction is the same at every reading, up to a number.** The system's energy operator is then fixed up to a change of basis and an added constant. For a derivative with respect to a continuous reading the conclusion fails.

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The theorem

Index the kinematical space by pairs (reading, system state). Let

$$H=h\otimes 1+1\otimes s,\qquad W=\sum_k|k\rangle\langle k|\otimes g_k ,$$

and suppose $WH=H'W$ with $H'=h'\otimes 1+1\otimes s'$. Compare blocks.

- Between different readings: $h_{lk}\,g_l=h'_{lk}\,g_k$ (`edge`).
- At one reading: $h_{kk}\,g_k+g_ks=h'_{kk}\,g_k+s'g_k$ (`diagonal`).

If $h_{lk}\neq 0$ and neither $g$ vanishes, the first line makes $g_l$ and $g_k$ proportional. Being proportional is an equivalence relation, so it spreads along any chain of nonzero matrix elements.

| Statement | Lean |
|---|---|
| If nonzero clock matrix elements connect all readings and no $g_k$ is zero, any two $g_k$ are proportional. | [Rigid](Rigid.lean) `rigid` |
| Where $g_k$ is invertible, $s'=g_k\,s\,g_k^{-1}+(h_{kk}-h'_{kk})$. | `law` |
| If $s'$ is a number, $s$ is a number. | `not_frozen` |
| If $h$ is diagonal on the dial, every frame built from matrices that commute with $s$ keeps the constraint. | `loose` |
| For any constraint $M$ that some frame makes free, $g_l\,M_{lk}=h_{lk}\,g_k$ between different readings. | `seen` |

All of this holds over any field and uses no inner product. The frame need not be invertible for `rigid`.

## The loop test

If a frame makes a constraint free, its block between readings $l$ and $k$ is $h_{lk}\,g_l^{-1}g_k$. Along a walk the frames cancel except at the ends (`path`), so around a closed walk the product is a number (`loop`). A closed walk with a product that is not a number excludes every frame (`obstruction`). In the example the blocks met on the round trip are $1$, $X$ and $Z$, the product is $ZX$, and no frame exists (`curved`). The [check](check.py) confirms this by trying all 110,592 triples of frames over the field with three elements.

The test is necessary and not sufficient. A frame frees a constraint exactly when it turns every block between different readings into a number times the frame and every block at one reading into one system matrix plus a number (`freed_iff`). A system matrix present at one of two readings passes the loop test and has no frame (`switched_loop`, `switched_not_free`).

For blocks between different readings the test is the balance of a gain graph. That a graph whose closed walks all have product one can have every gain removed is a lemma that Cavaleri and Donno, [arXiv:2111.12428](https://arxiv.org/abs/2111.12428), refer to Zaslavsky (1989). The blocks at one reading are outside that theory.

On a line of readings the test is empty: invertible neighbouring blocks always have the required form, and every closed walk by single steps gives a number (`line`, `line_loop`). The [JT clock](../jt/README.md) is this case.

## The ideal clock

In any ring, $dg-gd=gs$ implies $g\,(d+s)=d\,g$ ([Rigid](Rigid.lean) `derivative`). With $d=-i\,\partial_\tau$ and $g=e^{i\tau s}$ the hypothesis holds, and the frame removes $s$. This is the trivialization map of Höhn, Smith and Lock, [arXiv:1912.00033](https://arxiv.org/abs/1912.00033), Lemma 2. Stoica, [arXiv:2604.21805](https://arxiv.org/abs/2604.21805), Proposition 2, uses it to show that an ideal clock fixes nothing about the law. By `not_frozen` no clock matrix on a finite connected dial has such a frame unless $s$ is a number. More generally, $dg-gd=gs-s'g$ implies $g\,(d+s)=(d+s')\,g$ (`retarget`), so a derivative lets a frame exchange any system part, even one that varies with the reading, for any other.

The finite counterpart is exact. Let the clock have levels $0,\dots,N-1$ and the system levels among the same numbers. The map $(j,n)\mapsto(j+n \bmod N,\;n)$ is built from the clock's level shift and from system projectors. The dial of phase states is the basis in which the level shift is diagonal, so the map is a frame for that dial. It carries the constraint that counts the clock level alone to

$$j-n+N\,[\,j<n\,]$$

([Wrap](Wrap.lean) `wrap`, `raised`). This vanishes on the same pairs as $j-n$ (`same_physical`) and differs from it by $N$ on the pairs that wrapped (`differs`). So the frame that freezes the ideal clock fails at finite size by a term supported at the edge of the clock's band, and that term is zero on every physical vector.

That the generator of a finite history is fixed only up to multiples of $N$ is in Boette, Rossignoli, Gigena and Cerezo, [arXiv:1512.07313](https://arxiv.org/abs/1512.07313). Stoica's Theorem 1 draws from it that a finite clock that ticks round a circle is as ambiguous as an ideal one when only the tick and the solutions are given. The theorem above is about the energy operator, which that paper counts as extra data. The [check of prior work](../prior/README.md) compares the two.

Here the constraint is clock level minus system level. In the usual sign convention the system's energy operator is the negative of its level.

## The standard finite clock is connected

For levels $0,\dots,N-1$ and the dial of phase states, the clock matrix element between readings that differ by $m$ is $\frac1N\sum_j j\,\omega^{jm}$ with $\omega$ a primitive $N$th root of one. The [check](check.py) verifies $\big(\sum_j j\,\omega^{jm}\big)(\omega^m-1)=N$ in exact arithmetic for $N=2,3,5,7,11$, so no element is zero. The theorem applies with every pair of readings joined directly.

## Limits

- The theorem assumes the dial is given. Without a dial the split is not unique, as the [spectrum](../spectrum/README.md) examples show. Riakhovskiy, [Zenodo record 24421506](https://zenodo.org/records/24421506), counts the splits that remain. The [divisions](../divisions/README.md) note checks that count in Lean. The [questions](../questions/README.md) study gets the split from the questions of the clock, if these overlap.
- It assumes the constraint is exactly free in both descriptions. Nothing is proved about approximate freedom. For clocks whose readings overlap, the [questions](../questions/README.md) study has the approximate version, and a version for any interaction.
- The step from the ring identity to differential operators is not formalized.
- No earlier statement of the theorem was found. The nearest is Appendix A.2 of Rijavec, [arXiv:2204.11740](https://arxiv.org/abs/2204.11740), for an ideal clock and a hypothesis on states. See the [check of prior work](../prior/README.md). The core of the proof, that the frames are fixed along a tree of a connected graph, is in print for angles in Singer, [arXiv:0905.3174](https://arxiv.org/abs/0905.3174).
