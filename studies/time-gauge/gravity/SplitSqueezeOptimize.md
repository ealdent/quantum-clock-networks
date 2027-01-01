# Uniform squeezing at prescribed commutator strength

Import `SplitSqueezeOptimize` in `ADM.Split.Squeeze.Band`. Write $N=n+1$, $X=d^2N^3$, $R=r/N$ and $\eta=d^2r>0$. Then $XR=\eta N^2$ and
$$\frac{\mathrm{size}}{\eta}=\mathrm{rate}\left(\frac{1+X^3}{R}+R(1+X^4)\right),\qquad \mathrm{speed}=\mathrm{rate}(1+\eta N^2).$$

Theorem `speed_le` proves $\mathrm{speed}\le\mathrm{size}/\eta$. After multiplying the difference of the dimensionless factors by $R$, the nonnegative remainder is
$$X^3+\frac{(R-1)^2+1}{2}+R^2\left[(X^2-1/2)^2+(X-1/2)^2\right].$$

The explicit choice $r=N(1+\eta N^2)$, $d=\sqrt{\eta/r}$ has the required product and gives $X=\eta N^2/(1+\eta N^2)<1$. Theorem `best_identity` computes $\mathrm{size}/\eta=2\,\mathrm{speed}-\mathrm{rate}(2X+X^2+X^4)$. Thus this choice is within a factor of two of every admissible choice. Exact minimization is unnecessary for the scale comparison. Theorem `speed_top` covers arbitrary eventually positive parameter families and any grid map tending to infinity.

Replay `SplitSqueezeOptimizeBase`, then `SplitSqueezeOptimize`, after `SplitSqueezeBandSize`.
