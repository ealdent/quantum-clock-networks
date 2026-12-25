# How much does the hidden source have to change?

An apparently innocent dial can conceal a change elsewhere. In the [joint example](../Joint-test.md), changing a switch leaves the dial uniform and all the lamps independently fair. Yet the *pairing* of dial and lamps changes. Can an explanation in terms of a shared background get by with an arbitrarily small adjustment of that background?

For a fixed nonzero effect the answer is **no**. There is a sharp cost, and it can be attained for every individual switch comparison by the same model with local field replacements. This separates two physical requirements. The dial can be independent of the setting. The entire source feeding the remote readers cannot be independent of it if those readers use an unchanged rule.

## 1. What the bound assumes

Take two laws differing only at lab $i$. Let $D_i$ be the dial and **all reports outside $i$**. The distance between the two distributions of $D_i$ is $\delta_i$. Throughout, distance means total variation, the largest change in the probability of any event, equivalently half the sum of absolute probability differences.

For a shared-source explanation suppose there is a variable $L$ with law $\mu_x$ and a fixed rule $T_i$ such that

$$
P_x(D_i=d)=\sum_l\mu_x(l)T_i(d\mid l).
$$

The rule can depend on all the settings held fixed. It can produce arbitrary correlations at the remote labs. It must be a normalized probability law for each $l$ and be the same on the two sides. This is a **restriction on possible mechanisms**. No chronology is needed to state it. It would be violated if the test changes the remote device directly, if a central comparison reads the changed switch as an extra input, or in general if the accepted sample is selected by outcomes.

**Lower bound.** Write $x,z$ for the settings compared. Then

$$
\delta_i\le {\rm TV}(\mu_x,\mu_z).
\tag{1}
$$

Indeed, take the absolute value inside the sum over $l$ and use $\sum_dT_i(d\mid l)=1$. The same inequality holds with trace distance for a quantum source measured with one fixed measurement. For any event the corresponding positive operator $E$ lies between zero and identity. Its expectation difference cannot exceed the trace of the positive part of the difference of the two density operators, which equals half the trace norm. Take the event maximizing the observed probability difference.

If the source contains the dial $K$ with unchanged distribution, (1) lower bounds the **average change of the remaining hidden distribution given the dial**. This follows by factoring out the common probability of each $K$ in the variation sum. Independence of $K$ alone is a much weaker test. If the reader rule itself can change by at most $\epsilon$ in total variation uniformly over the source, the triangle inequality gives the relaxed bound $\delta_i-\epsilon$. If a measured event changes by $d$ and each measured event probability has absolute error at most $e$, the defensible bound from that event is $\max(0,d-2e-\epsilon)$.

This data processing inequality is elementary. The issue is whether it can be saturated **simultaneously** with fixed local factors for independent switch replacements.

## 2. Constructing one optimal source for every single-switch comparison

Let $y$ be the complete accessible table entry. Take any finite family of distributions of the form

$$
P_x(y)=p(y)+\sum_i x_i a_i(y),\qquad
\sum_y p(y)=1,\qquad \sum_y a_i(y)=0,\qquad
\sum_i|a_i(y)|<p(y).
\tag{2}
$$

Here $|x_i|\le1$. The last condition is precisely strict positivity at the corners of the whole setting cube. Assume for each $i$ that deleting site $i$'s own report loses no total variation for an $i$-change. In the joint model we prove this below. Without this last assumption the construction still realizes the full-table distance, which can exceed the lower bound for remote data.

Choose any positive numbers $b_i$ summing to one. Split the baseline probability at each $y$ among hidden addresses $s$ by

$$
w_s(y)=|a_s(y)|+b_s\left(p(y)-\sum_j|a_j(y)|\right).
$$

Take $L=(y,s)$ with law

$$
\mu_x(y,s)=w_s(y)+x_s a_s(y).
\tag{3}
$$

Every weight is positive. Summing over the address yields (2). For two settings differing at $i$, **all the difference lies at address $i$**. Summing away the address cannot cancel any signed difference. Thus the variation of this source equals that of the complete table and, by the deletion assumption, that of the remote data. This holds for every choice of the other settings, with the same source and the same parameters. Multi-switch distances can be larger in the source because changes at different addresses can cancel in the data.

**Physical implementation.** Give the center the fixed weight $w_s(y)$ and give leaf $j$ a sign $u_j$ with local factor $(1+x_j u_j)/2$. Couple the center to just the addressed leaf by the factor

$$
1+u_s a_s(y)/w_s(y).
$$

Equivalently use one pair potential for each leaf, inactive unless its address matches. All interactions are finite, because $w_s(y)>|a_s(y)|$ and $|x_j|<1$ for finite fields. Summing over the signs produces (3). Changing a switch touches only the field on its own sign. The remote table can be read from the center or by exact copies at the leaves. An exact copy considered as a separate degree of freedom uses a constraint. The next construction avoids that constraint at arbitrarily small extra cost.

The address split matters. Simply storing the full distribution as a central lookup table would generally make the central energy depend on all the settings. Here the central energy and its interaction terms are fixed across every replacement. The center can be large, of size $n$ times the number of entries in the table.

## 3. Exact answer in the joint model

Take $y=(k,v)$ and use $p=1/(n2^n)$ and $a_i(y)=p\lambda h_i(k)\sum_j g_{ij}v_j$ from [equation (4)](../Joint-test.md). Maximizing $|G|$ over all signs $u$ at fixed $k,v$ aligns those signs with their respective coefficients. The hypothesis $\lambda\max |G|<1$ therefore supplies the strict slack in (2). Each coefficient sums to zero. Because $g_{ii}=0$, the signed difference for a switch at $i$ is independent of $v_i$. Dropping $v_i$ loses no variation. Summing the absolute difference over $k$ uses $\sum_k|h_i(k)|=2(n-1)/n$. The minimum possible source distance is consequently

$$
\boxed{\displaystyle \delta_i =
\lambda |x_i-z_i|\frac{n-1}{n^2}
\,\mathbb E_{\rm fair}\left|\sum_{j\ne i}g_{ij}V_j\right| .}
\tag{4}
$$

The expectation is over independent fair signs. A single joint event can witness this full distance by retaining precisely the entries where the difference is positive. This is a statistic of the complete distributions, without discarding trials.

For the three scrambled masks of sizes $3,0,1$, take $\lambda=1/32$ and flip one setting between $-2/3$ and $2/3$.

| Size of the source lab's mask | Nonzero gains | Mean absolute sign sum | Minimum distance |
|---|---|---:|---:|
| 0 | 1, 3 | 3 | $1/36$ |
| 1 | 2 | 2 | $1/54$ |
| 3 | None | 0 | 0 |

**Removing hard report copies.** Choose $\lambda\max|G|<q<1$. In the center construction use the coefficients $a_i/q$. Send each latent report sign $v_j$ to a distinct leaf with positive conditional probability $(1+qv_j y_j)/2$ of observing sign $y_j$. Constant terms are unchanged by this symmetric noise. Every term linear in a single report sign is multiplied by $q$, exactly undoing the rescaling. This also works before averaging the internal switch variables $u$, since the original interaction is linear in the reports for fixed $k,u$. The complete law of $(k,u,y)$ is exactly the original one. The source distance is $\delta_i/q$ for each switch. It approaches the lower bound as $q$ approaches one. The dial here is the central observable, with optional noisy copies or conditional probes as in the joint note. This limit concerns the cost of realizing distinct **report** leaves with finite interactions. It gives an infimum and makes no claim of exact attainment with strictly positive independent output noise.

## 4. Where to draw the physical conclusion

An unchanged complete source and unchanged remote rule would force zero response. A shared *record* can stay perfectly neutral while its hidden support changes by exactly the required amount. A bound on admissible changes of the complete source, derived independently of the response data, would be informative. Inferring that stability just from the dial would assume the key point. This test cannot identify a temporal mechanism from response data alone. It specifies quantitatively what one competing class of explanations must pay.

[Source.lean](Source.lean) checks the finite contraction, share normalization and positivity, marginal, equality of absolute masses for every one-coordinate comparison, and the two-sign factor identity. The physical implementation, quantum extension, noise limit and model-specific evaluation are written proofs. [check.py](check.py) verifies all 192 conditional weights at each of $q=1,9/10,99/100$ and checks 72 oriented single-switch comparisons using exact fractions.
