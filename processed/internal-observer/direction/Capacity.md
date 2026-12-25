# How many usable records fit in already occupied memory?

A reversible encoder receives one fair classical command and $k-1$ maximally mixed qubits independent of that command. It has $k$ slots in total, with no other destination for discarded information. Can a resident read the command at several separate locations, while a change to the command still requires touching only one slot?

For three slots the best common accuracy is **75% per slot**. A joint read is perfect. Any single-slot edit then changes the decoded command at most **half the time** on a uniform test. An initially random cell is not the same resource as a cell of known value. This calculation also counts the command slot as part of the eventual display.

## Sharp score

Read the signs $y_i=\pm1$ of all $k$ slots in fixed local bases. The choice $A$ has values $\pm1$. The average input is maximally mixed, so the output of any unitary encoder remains so, including encoders that create entanglement. Thus $y$ is uniform. Put $a(y)=\mathbb E[A\mid y]$, $p_i=\Pr[y_i=A]$ and $b_i=2p_i-1$. Then, for arbitrary real $w_i$,

$$
\sum_i w_i b_i
=\mathbb E\!\left[a(y)\sum_i w_i y_i\right]
\le \mathbb E\left|\sum_i w_i y_i\right|.
$$

This elementary sign inequality is standard in Boolean function analysis, including [O'Donnell's lectures on majority and influence](https://www.cs.cmu.edu/~odonnell/papers/barbados-aobf-lecture-notes.pdf). It does not require a quantum argument once the joint weights have been reduced to this form. Each weighted bound is attainable by a reversible basis permutation. Assign the logical sign of each output to the sign of the weighted sum, breaking zeros in opposite pairs $y,-y$ so that exactly half the outputs carry each command. The old words enumerate the outputs of each sign.

One perfect single-slot report forces all the others to be at chance, since the outputs are independent in the unconditional test. In fact, if no local bases are fixed and one slot can distinguish the two commands perfectly, the two input sectors must occupy the two orthogonal one-qubit eigenspaces tensored with the **entire** rest. Their conditional density matrices are uniform there. No measurement of the other slots can help.

For $k=2n+1$ odd, maximizing the unweighted sum requires $a(y)=\mathrm{Maj}(y)$, the majority sign, with no ties. Each slot then has bias

$$
b_*=\mathbb E[y_i \mathrm{Maj}(y)]
=\binom{2n}n/2^{2n}.
$$

Hold the other signs fixed. Unless they tie, varying $y_i$ has no influence and its expected product with the majority is zero. In a tie that product is one. This proves the formula. The maximum possible **minimum** individual accuracy is $(1+b_*)/2$ by the sum bound and symmetry. The permutation $F$ in [the response law](README.md) works at every odd width. Complement the whole word if the first sign disagrees with the majority. This condition survives complementation, so the rule is its own inverse. The output majority equals the old first sign.

| Total slots | Best common local accuracy | Best one-slot chance to flip the optimal collective record |
|---:|---:|---:|
| 1 | 100% | 100% |
| 3 | 75% | 50% |
| 5 | 68.75% | 37.5% |
| 7 | 65.625% | 31.25% |

The optimum is rigid even for quantum encoders. The encoded command observable $A'$ has eigenvalues $\pm1$ and diagonal entries $a(y)$ in the display basis. At equality every diagonal entry has absolute value one, so each basis state is an eigenstate and $A'$ is exactly majority. Phases or rotations within one sign subspace are unconstrained. Near the optimum the decode error obeys

$$
2\Pr[A\ne\mathrm{Maj}(y)]\le
\mathbb E\left|\sum_i y_i\right|-\sum_i b_i .
$$

Indeed a wrong sign costs twice the absolute margin, at least two. For even widths the weighted inequality still holds. The odd-width rigidity statement uses the absence of ties.

## Which side admits a local command change?

For the optimal odd-width encoder, give a device access to a fixed set of $r$ slots. The device has no side information about the rest or the old sign. Score whether the collective sign is reversed, on the uniform ensemble with the old sign resolved. With $S$ the sum of untouched signs and $W$ the sum of touched signs,

$$
\max_{\text{unitary on the }r\text{ slots}}\Pr[\text{reversal}]
=\Pr[|W|>|S|].
$$

To prove it, fix input and output strings $u,v$ on those slots. Let $f(u)=\Pr_S[S+W(u)>0]$. The success sets as functions of $S$ are nested, so the reversal probability conditional on $u,v$ equals $|f(u)-f(v)|$. A local unitary sends basis strings to conditional probabilities given by squared matrix entries. Both marginal strings are uniform. The mean reversal probability is at most $2\mathbb E|f(u)-1/2|$ by the triangle inequality. Complementing every touched sign attains this bound since $f(-u)=1-f(u)$. Such a complement changes the sign precisely when the touched sum dominates in magnitude. The same argument covers any local channel preserving the maximally mixed state.

If the device can reset slots irreversibly, the optimal probability becomes $\mathbb E|f(u)-1/2|+\max_v f(v)-1/2$, by choosing the more distant endpoint for every $u$. This is attainable by measuring the local sum and preparing all signs for the opposite verdict. That test grants additional resources. Both formulas reduce to $b_*$ for one slot. With $r<k$ neither permits certainty for all words, since probability one would require $|f(u)-f(v)|=1$ for every occupied pair, whereas some $u$ has $0<f(u)<1$ whenever at least one sign is missing.

In the response law, reversing the command on one concentrated slot is an algebraic property of the identified link. The collective support on the other side can therefore be distinguished by a local-control test on unknown inputs. A ranking by number of slots silently assumes the physical partition is fixed. The ranking gives no rule that the easier edit occurs first.

## Scope

This is an encoding theorem for a closed register with its specified input ensemble. A separate entropy sink, initially correlated old words, initially polarized spins or additional slots can improve the individual scores. The uniform test describes the conditional $R$ **display measurement statistics** of the normalized ground projector with fair cues. At fixed $b,d$ the command is biased. One should not apply the fair-ensemble bound separately to those sectors. For comparison with thermodynamic analyses of actual measurement protocols see [Guryanova, Friis and Huber, Quantum 4, 222 (2020)](https://arxiv.org/abs/1805.11899). The finite inequality here uses no model of cooling or time evolution.

[Capacity.lean](Capacity.lean) proves the weighted bound for arbitrary joint weights, near-equality estimate and the doubly stochastic edit inequality. [Response.lean](Response.lean) checks the three-slot permutation and exact decoding. [check.py](check.py) enumerates odd widths through eleven, all edited subset sizes and all local permutations on up to three slots. The reduction from unitaries and the general counting and attainment arguments are written here.
