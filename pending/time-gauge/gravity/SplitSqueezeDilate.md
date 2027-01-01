# Amplitude reduction of the squeezed uniform normal

Import `SplitSqueezeDilate` for `ADM.Split.Squeeze.reduce_width`. It holds on every grid, for arbitrary real amplitude $d$, real momentum ratio $r$, real $t$ with $|t|\le 1$, and complex scalar subtraction $c$.

Writing $v(d,r)$ for the embedded vacuum response and $\Omega$ for the embedded vacuum,
$$\|v(td,r)\|\le t^2\|v(d,r)-c\Omega\|.$$

The proof in `SplitSqueezeDilateBase` combines the kinetic and potential contributions at each degree before taking norms. This preserves any interference between them. Cancellation of the constant and first variations after the site sum leaves only degrees $2$ through $10$. The vectors at those distinct degrees are mutually orthogonal and orthogonal to the vacuum. Thus
$$\|v(d,r)-c\Omega\|^2=|c|^2+\sum_{k=2}^{10}|d|^{2k}\|v_k(r)\|^2.$$
Each term in the sum contracts by $|t|^{2k}\le t^4$. The estimate needs no smallness condition on $d^2\,\mathrm{count}(n)$, and applies to the response on the vacuum.
