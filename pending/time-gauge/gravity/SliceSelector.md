# Positive local dilations at fixed spatial resolution

All results below are in `ADM.Slice.Selector`. Here `LocalAction.Torus.chord` is half the largest of the three unit-circle chords.

## Construction

Write $\mathcal H=L^2(\mathbb T^3;E)$ with probability Haar measure, project $x$ to $x/(2\pi)$ modulo 1 in each circle, and take $Jv$ constant and $T_d$ to be translation by $d$. The translation-fixed subspace equals $J(E)$ (Fubini applied to the identity between translates). Translation is strongly continuous. For $0<\delta\le1$ take the closed product cell $C_x$ of radii $\delta/(2\pi)$ centered over $x$. The cell mass is $p=(\delta/\pi)^3$. Define

$$
(A_{\delta,x}(G)u)(z) = p^{-1} \mathbf1_{C_x}(z) G u(z).
$$

Its compression is exactly $G$. It preserves adjoints and positivity, and is covariant on all inputs. Two cells have disjoint support whenever the chord of their centers exceeds $\delta$. This gives zero products in both orders on the full Hilbert space for **any** two bounded physical operators. The same cell rule works simultaneously at every pair of times with a shared positive resolution. Use $\min(\delta,1)$ for larger resolutions. If the resolution tracks $|t-r|$ the pairwise rule concerns $r\ne t$.

## Why the auxiliary corner matters

Let $P=JJ^*$ and $Z_x(v)=A_{\delta,x}(1)Jv-Jv$. Then $J^* Z_x=0$ and $\|Z_xv\|^2=(p^{-1}-1)\|v\|^2$. The lower-left map is $Z_xG$. The lower-right corner sends $Z_xv$ to $(p^{-1}-1)Z_xGv$, and sends $Z_yv$ to $-Z_xGv$ at separated sites. The latter term cancels the contribution to the lower-left product which forced the zero-corner obstruction in SliceBlockLimit. This time the construction uses a genuine, and generally large, auxiliary action.

## Exact cost and optimality within the support restriction

For each physical input and arbitrary $G$,

$$
\|A_{\delta,x}(G)\|=(\pi/\delta)^3\|G\|,\qquad
\|A_{\delta,x}(G)Jv\|^2=(\pi/\delta)^3\|Gv\|^2.
$$

Thus the operator cost is cubic, the RMS input cost has exponent $3/2$, and the budget $\delta\|A_{\delta,0}(G)Jv\|$ is eventually bounded exactly when $Gv=0$. Every positive $R$ with compression $G$ satisfies $\|RJv\|^2\le\|R\|\operatorname{Re}\langle v,Gv\rangle$. The static selector for $G=1$ attains equality for every input and site.

For $0<\delta\le\pi/6$, an $n^3$ full-period lattice with $n=\lfloor\pi/\delta\rfloor-1$ has pairwise half-chord strictly above $\delta$. The minimum chord is bounded below by $\sin(\pi/n)$, and the cubic Taylor bound suffices. For a covariant output $w$ on a fixed input, orthogonal at separated sites, projection of the sum of these $n^3$ translates and Pythagoras give

$$
(\pi/\delta-2)^3\|J^*w(0)\|^2\le\|w(0)\|^2.
$$

With a positive operator at the origin and orthogonal outputs on each input, the operator norm is at least $(\pi/\delta-2)^3\|G\|$. The same lower bound holds for any uniform operator bound for self-adjoint, product-zero separated readings compressing to $G$, even without translation assumptions. The sum over the lattice has norm bounded by the largest summand because all distinct products vanish. These lower and upper constants agree to leading order as $\delta\downarrow0$. Orthogonality or zero product is essential to these particular lower bounds. Commutation alone is weaker.

## Lean entry points

* `SliceSelectorBase`, `Space`, `Action`, `Compress` give `cell_mass`, `cells_disjoint`, `T_continuous`, `fixed`, `A_ae`, `equivariant`, `disjoint`, `local_product`, `A_adjoint`, `A_nonneg`, `A_compress`, `moves`.
* `SliceSelectorCost`, `Times`, `Positive` give `cost`, `output_sq`, `excess`, `local_on`, `scaled_sq`, `budget_iff`, `positive_output`, `saturation`.
* `SliceSelectorGrid`, `Packing`, `Optimal` give `lattice_size`, `packing`, `positive_price`, `disjoint_price`.
* `SliceSelector` imports the generic chain and gives `leak`, `Z_orthogonal`, `Z_norm_sq`, `Z_injective`, `same_corner`, `separated_corner`, `every_pair`.
* `SliceSelectorMetric` additionally imports the unshifted injectivity proof. `spatial_compress`, `spatial_self`, `spatial_covariant`, `spatial_zero` treat all nine entries of the evolved spatial metric on one common space. `physical_pair` instantiates `LocalForm.LocalOn` with zero error on arbitrary times and inputs for the 01 signal. `physical_budget` shows the critical RMS budget fails on **every nonzero** input for this signal at every $h>0$.

These are support-localized multipliers that agree with the desired readings under compression. Separated correlations vanish identically, even at equal times, so this construction supplies no evidence for the right spacelike correlations, constraint algebra, Einstein propagation in the auxiliary sector, or a uniformly bounded pointlike field. The lifted signal is not unital. Its spatial mask is a sharp indicator, and allowed resolutions stay positive. No optimality is claimed among general commuting dilations.
