# Three phases determine the real disk offset

`TorusGravitonSurveyCircle` uses the profile in
`TorusGravitonSurveyBase`. All declarations are in
`ADM.Quantum.Osgood.Pair.Survey`.

Let $m_b(w)=(w-b)/(1-bw)$ with real $|b|<1$ and $|w|<1$.
Suppose $m_b(w_j)=m_d(z_j)$ for three samples. Each triple has
constant modulus below one. The two radii may differ. For the first
triple require $w_j=w_0r^j$, $w_0\ne0$, $|r|=1$, $r^2\ne1$.
No angular spacing is imposed on the competing triple.

Write $A=1-bd$ and $B=d-b$. Clearing denominators gives
$(A+Bw_j) z_j=B+Aw_j$. Subtracting the squared moduli for indices
$j$ and zero gives

$$
2AB(1-|z_0|^2)(\Re w_j-\Re w_0)=0.
$$

If $b\ne d$, every point of the first triple has the same real
part. The only possibilities on its circle are $w_0$ and its
conjugate. The phase hypotheses give three distinct points.
Thus `circle` proves $b=d$, and `mob_injective` then recovers each
input. `mob_den` certifies the cleared denominators are nonzero.

For $b=\tanh t$ and $w=\tanh(x)z$ with $|z|=1$, `abs_tanh`
ensures the open disk bounds, `tanh_injective` recovers $t$ from
$b$, and `profile_continuous` proves continuity on the whole
unit-phase domain. Circle uniqueness requires a nonzero first
radius and a nondegenerate phase step. It supplies neither a
noise bound nor a choice between signs of an unknown initial
amplitude and phase.
