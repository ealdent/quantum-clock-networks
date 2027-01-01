# Finite-mode neutral packets with a hard particle cap

Import `TorusCappedPacket` and open `ADM.Quantum.AntiWick.Infinite.Packet`.
For a nonzero balanced label α vanishing outside a finite mode set R, write
$P = \sum_{i\in R}\lVert\alpha_i\rVert^2$ (`Capped.power_eq_sum`).
The assumptions already force R to be nonempty.

`exists_capped_packet R α hb hne hs C hC` applies for every fixed $C>P$.
It gives a localized neutral family, orthogonal to the vacuum and in
`TorusAtlas.Clip.Boundary.particles` at every parameter. Each occupied mode
lies in R. For all sufficiently small positive h, every nonzero coefficient
has $1\le |\mu|\le\lfloor C/h\rfloor$.
`Capped.exists_window` gives the finite set explicitly and proves unit norm
for all real parameters.

The construction cuts the normalized neutral projection of the coherent
state. Scaling the label by $\sqrt{C/P}$ bounds the discarded upper tail
by a probability law times $\exp(-I/h)$, where
$I=C\log(C/P)-(C-P)>0$. The original vacuum weight is $\exp(-P/h)$.
By `Fixed.subexponential`, the squared norm lost after neutral projection
is eventually at most $\exp(-\min(P,I)/(2h))$ (`Capped.raw_rate`).
Renormalization therefore preserves localization. For $h\le 0$ or when the
truncation vanishes, the family reuses one fixed normalized truncation.
The theorem makes no claim at the threshold $C=P$ or about time evolution.
