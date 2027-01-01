# Beyond the pair test in the ADM algebra

The [pair theorem](SplitGravity.lean) controls three **pairs** on fixed polynomial states and subsequent linear probes. The studies below construct longer products or shift operators in other models. None of the primary texts checked establishes the comparison below for the [Lorentzian density-six symbols](SplitSources.md). This AI-assisted comparison used Consensus for discovery and checked primary texts. It makes no priority claim.

## Third-normal test

Set \(\beta=(\det q)^4\operatorname{adj}(q)(f\,dg-g\,df)\). Let \(B_N\) independently discretize \(D_{\beta(q)}\). On one grid sequence, between fixed polynomial states, require
\[
 \frac{[[C_{f,N},C_{g,N}],C_{h,N}]}{i^2}
 \quad\text{and}\quad \frac{[B_N,C_{h,N}]}{i}
 \quad\longrightarrow\quad
 W\!\left(C_{\beta(h)-5h\,\mathrm{div}\beta}+D_{\{\beta,C_h\}}\right).
\]
The product rule gives the last term because the shift varies. Wick order the whole symbol. Compare Bojowald, Duque & Shah [1, (70)–(71), (76)](https://arxiv.org/pdf/2410.18807#page=23) for ordinary classical lapses. Jacobi cancels the cyclic sum even if individual terms diverge. Comparing only the two left sides could miss a shared error.

[The test now fails](SplitThreeTest.md) in this specific regularization for `f = 1` and `g = h = cos(x₀)`. The reported test takes the new normal on the left, reversing both signs compared with the display. The independent comparison is for one fixed linear combination of entries. The fully Wick-ordered classical tree has a form limit by [once_converges](SplitThreeCompare.lean).

## Primary results and limits

* **Long products.** Varadarajan [2, (1.1)](https://arxiv.org/pdf/1802.07033#page=3) treats Euclidean \(U(1)^3\), weight \(4/3\), one contributing charge-network vertex. [Successive limits (8.10)](https://arxiv.org/pdf/1802.07033#page=58) give dual actions of strings of length \(n\le k-1\) on a \(C^k\) slice [(10.8)–(10.9)](https://arxiv.org/pdf/1802.07033#page=75). [Sections 10.2–10.3, through (10.67)](https://arxiv.org/pdf/1802.07033#page=85) replace disjoint adjacent commutators within strings by electric-diffeomorphism commutators. One can subtract triple products. Matching nested brackets to their classical counterparts is explicitly set aside [`12(3)](https://arxiv.org/pdf/1802.07033#page=100).
* **Density six.** Thiemann [3, (2.12)–(2.13)](https://arxiv.org/pdf/2405.01212#page=7) gives \((\det q)^{5/2}\mathcal H_{\rm ADM}\), degrees ten and eight. His [worked brackets](https://arxiv.org/pdf/2405.01212#page=18) use Euclidean connection variables at density two, with cutoff limits chosen per grouped term [Prop. 3.2, (3.73)–(3.74)](https://arxiv.org/pdf/2405.01212#page=25) and [regulator dependence, (3.210)](https://arxiv.org/pdf/2405.01212#page=49).
* **Spatial operators.** Thiemann [4, Def. 8.3, Prop. 8.1, (8.44)](https://arxiv.org/pdf/2405.01201#page=34) obtains shift brackets as weak limits of cutoff commutators. [Prop. 5.3](https://arxiv.org/pdf/2405.01201#page=24) finds no translation- and reflection-invariant kernel implementing every shift on his scalar Fock domain above one spatial dimension. [Kernel (5.17)](https://arxiv.org/pdf/2405.01201#page=21) handles the antisymmetrized transport part. In his half-density variables with matter [5, ``4–5](https://arxiv.org/pdf/2606.28788#page=24), Gauss and shift operators preserve \(D_0\), allowing repeated actions. Equations (5.3)–(5.5) give covariance of a normal **form**. [Page 27](https://arxiv.org/pdf/2606.28788#page=27) defers the two-normal bracket.
* **Reduced fields.** For one-polarization cylindrical waves, Varadarajan [6, `3, (13), Lemmas 1–2](https://arxiv.org/pdf/gr-qc/9910043#page=5) obtains symmetric local energy operators for suitable radial smearings on vacuum and smooth rapidly decreasing finite-particle packets, with [negative expectations (46)](https://arxiv.org/pdf/gr-qc/9910043#page=12). Cho & Varadarajan [7, (4.40), (5.1)–(5.22)](https://arxiv.org/pdf/gr-qc/0605065#page=17) find generic radial shifts fail on the vacuum and [leave product domains open](https://arxiv.org/pdf/gr-qc/0605065#page=24). In \(1+1\) parametrized field theory Thiemann & Zwicknagel [8, (2.43), (2.47)–(2.52)](https://arxiv.org/pdf/2207.08290#page=10) have a [common, non-invariant operator domain](https://arxiv.org/pdf/2207.08290#page=21). The [weak cutoff limit](https://arxiv.org/pdf/2207.08290#page=36) retains the Virasoro central term.
