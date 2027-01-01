# What can a field measurement tell us about Gowdy areal time?

**The high-frequency coefficient that carries the area is already in the Gowdy literature.** Niedermaier and Sedighi Jafari give it for the squared mode amplitude in their Hadamard analysis. After scaling, their expansion immediately yields the area from exact high-frequency powers in that class. The questions in [AREA](AREA.md) and [AREA-PHASE](AREA-PHASE.md) are how little control of the unknown state suffices, when that control propagates, and what a detector restricted to finitely many harmonics can resolve. These questions require specifying both the canonical variables and the available data.

Equation and page references below use the linked preprints unless otherwise stated. Calculations labeled as deductions are comparisons made here.

## Closest precedent for the signal

Niedermaier and Sedighi Jafari, [*Asymptotic velocity domination in quantized polarized Gowdy cosmologies*](https://doi.org/10.1016/j.aop.2026.170492), Annals of Physics **490**, 170492 (2026), use logarithmic time and a Wronskian-normalized raw mode $T_k$. Set their reference unit to one, so $\tau=\log t$. Their [Eqs. (2.19)–(2.21)](https://arxiv.org/pdf/2509.13162#page=12), [Eq. (4.4) and Hankel example (4.6)](https://arxiv.org/pdf/2509.13162#page=30) and [rescaling (4.7)](https://arxiv.org/pdf/2509.13162#page=31) give, in the real oscillator normalization of this study, for fixed $t>0$ and $x=kt$,

$$
P_k=2\langle X_k^2\rangle=2kt\,|T_k(\log t)|^2
  = 1-\frac{1}{8x^2}+\frac{27}{128x^4}+O(x^{-6}).
$$

The paper also gives a large-mode initial-data matrix in [Eq. (4.24)](https://arxiv.org/pdf/2509.13162#page=35). Its [definition following Eq. (3.16) and Result 3.1](https://arxiv.org/pdf/2509.13162#page=20) concern independence of the reconstructed two-point function from the reference time used for Cauchy data. The weighted occupation question asks whether the **same history** stays close enough to the instantaneous oscillator at two distinct times. A change of initial-data coordinates does not settle that question.

**Deduction.** Multiply $1-P_k$ by $8k^2$ to read $t^{-2}$. For centered Gaussian positions the cosine probability is $F(P_k)=(1+\exp(-P_k/4))/2$, hence $k^2[F(P_k)-F(1)]\to \exp(-1/4)/(64t^2)$. Both limits follow directly from the published coefficient. For a non-Gaussian input, variance alone does not determine a characteristic function. [AREA, Eq. (3)](AREA.md#from-the-weyl-algebra-to-a-bounded-detector) controls that function directly by the excitation. Even pointwise convergence after multiplication by $k^2$ can fail at the critical weight. For example, replacing $1/r_k$ by $1/r_k+c/k^2$ in the pure, radially squeezed position covariance $P_k$ only at $k=2^j$, with $c>0$ and $Q_k=1/P_k$, costs $O(k^{-4})$ per replaced oscillator. The sum of $k^3$ times this cost converges, but the rescaled probability has two subsequential limits. The logarithmic average handles these vectors.

**Scope of the source.** The [discussion after Eq. (4.3)](https://arxiv.org/pdf/2509.13162#page=29) explicitly assumes a dimensional extension of a cited lemma. The authors discuss circle modes and infrared subtraction around Eq. (4.5). The source for the general Fourier criterion is Banerjee and Niedermaier, [Theorem 5.1, Eq. (5.21)](https://arxiv.org/pdf/2305.11388#page=32), [J. Math. Phys. **64**, 113503 (2023)](https://doi.org/10.1063/5.0160180). The Gowdy coefficient can be checked for the explicit Hankel solution independently of this generalization. No classification of Hadamard states is needed for the weighted estimates.

## What is fixed by the quantization?

* **Time and canonical pair.** The area of the isometry orbits supplies the time coordinate up to an overall factor after gauge fixing. See [Cortez, Mena Marugán and Velhinho, p. 11](https://arxiv.org/pdf/gr-qc/0702117#page=11). In [Corichi, Cortez and Mena Marugán, Eqs. (3.9)–(3.12), (4.1)–(4.2)](https://arxiv.org/pdf/gr-qc/0603006#page=7), the new pair is $y=\sqrt t\,q$, $p_y=(p_q+q/2)/\sqrt t=y'$. Its equation is $y''+[k^2+1/(4t^2)]y=0$. Their [Eqs. (4.6)–(4.11)](https://arxiv.org/pdf/gr-qc/0603006#page=8) use the frequency-$k$ complex coordinates for $k>0$. Their [Eq. (6.12) and discussion after (6.15)](https://arxiv.org/pdf/gr-qc/0603006#page=12) give a large-$k$ Bogoliubov coefficient of order $k^{-2}$ in this convention and unitarity on the constraint kernel. The $k^{-2}$ estimate refers to a different reference from the instantaneous frequency $\omega_k=\sqrt{k^2+1/(4t^2)}$. [Phys. Rev. D **73**, 084020 (2006)](https://doi.org/10.1103/PhysRevD.73.084020).
* **Representation.** For a fixed field choice, invariance of the complex structure under circle translations and unitary dynamics select a Fock representation up to unitary equivalence. See [Corichi, Cortez, Mena Marugán and Velhinho, Proposition 4 and §5](https://arxiv.org/pdf/gr-qc/0607136#page=15), [Class. Quantum Grav. **23**, 6301 (2006)](https://doi.org/10.1088/0264-9381/23/22/014). This allows many vectors with different occupation tails.
* **Residual freedom.** In the class of time-dependent, spatially uniform point scalings with inverse momentum scaling and additive momentum term, the scaling **relative to** $y$ must be constant. A shift $p_y\mapsto p_y+g(t)y$ remains possible. Requiring a Fock vacuum in the evolution generator's domain for every positive time further selects the standard momentum after fixing the transformation at a reference time. See [Cortez, Mena Marugán and Velhinho, Eq. (18)](https://arxiv.org/pdf/gr-qc/0702117#page=7), [Eq. (39), conclusions and Appendix B, especially (B8)–(B9)](https://arxiv.org/pdf/gr-qc/0702117#page=10), [Phys. Rev. D **75**, 084027 (2007)](https://doi.org/10.1103/PhysRevD.75.084027). This is an extra generator-domain criterion. It does not prescribe this study's weighted sum for arbitrary states. The effective space for the wave equation is a circle despite the $T^3$ spatial topology of the spacetime. The dimension matters for the allowed shifts, as explained by [Cortez et al., pp. 30–31](https://arxiv.org/pdf/1202.6330#page=31).
* **Physical observations.** [Corichi et al., Eqs. (50)–(51)](https://arxiv.org/pdf/0710.0277#page=13) identify the invariant subspace and the compact-group projector $\Pi$. On an invariant vector, $\Pi A\Pi$ has the expectation of the translation average of $A$. A cosine member alone depends on the spatial origin. A sum of squares of the two real position components at fixed $k$ already commutes with rotations of that pair. These statements concern the residual gauge group of the reduced system.

## Raw and scaled experiments

Torre constructs sets of **raw** configurations with probability zero at one time and one at another in the original Schrödinger quantization. See [Eqs. (5.13)–(5.18)](https://arxiv.org/pdf/gr-qc/0607084#page=12), [Class. Quantum Grav. **24**, 1 (2007)](https://doi.org/10.1088/0264-9381/24/1/001). The explicit full-versus-null statement is Eq. (5.18). For the **scaled** field, [Corichi et al., discussion between Eqs. (68) and (69)](https://arxiv.org/pdf/0710.0277#page=18), [Phys. Rev. D **76**, 124031 (2007)](https://doi.org/10.1103/PhysRevD.76.124031), prove mutual absolute continuity of the evolved Gaussian measures. Neither result identifies an unknown state from finitely many modes. Mutual absolute continuity concerns null sets of configurations. The decoder in [AREA](AREA.md) takes a sequence of probabilities, which is different data from one sampled configuration.

**Deduction.** Write $X=\sqrt{kt}\,q$ and $Y=p_y/\sqrt k$. The unsheared momentum is $p_q/\sqrt{kt}=Y-X/(2kt)$. Matching two centered Gaussian laws of $(X,Y)$ across candidate labels need not match raw position scales or the unsheared mixed covariance. Conversely, synthesizing $\cos X$ from an absolutely calibrated raw $q$ requires the very factor $\sqrt{t}$ under investigation. A common, label-independent physical coupling to $X$ would be an additional apparatus assumption. A comparison that is invariant under a common position gain avoids this particular calibration problem.

### Comparing two Fourier powers without the common gain

There is a statistical precedent for forming ratios of squared Fourier amplitudes. [Zhang and Tu, §2.2, Eqs. (2.4)–(2.5)](https://arxiv.org/pdf/1705.04821#page=4), [Statistica Neerlandica **76**, 254 (2022)](https://doi.org/10.1111/stan.12259), compare periodograms on offset frequency grids of two series and use an asymptotic $F(2,2)$ law. [Sulis, Mary and Bigot, Eq. (9)](https://arxiv.org/pdf/1702.02049#page=4) and [Eq. (17)](https://arxiv.org/pdf/1702.02049#page=6) divide by a training spectrum at the same frequency to remove unknown noise power. Their $F(2,2L)$ cumulative distribution at $L=1$ is $u/(1+u)$. [IEEE Trans. Signal Process. (2017)](https://doi.org/10.1109/TSP.2017.2652391). These are classical spectral tests. The different-frequency comparison below uses a known leading frequency dependence in one field.

There is a closer **quantum measurement** analogy for both effects in [the raw-coordinate meter](../../papers/areal-time/paper/meter.tex). [Żukowski, Laskowski and Wieśniak, Eqs. (2) and (4)](https://arxiv.org/pdf/1508.02368#page=1), [Phys. Rev. A **95**, 042113 (2017)](https://doi.org/10.1103/PhysRevA.95.042113), normalize the difference of two output photon counts by their sum **on each trial**. The normalized contrast $S=(v-u)/(v+u)$ gives the smooth fraction $v/(u+v)=(1+S)/2$, including the half-value convention at zero when $S=0$. [Schlichtholz, Woloncewicz and Żukowski, Eq. (2)](https://arxiv.org/pdf/2112.00084#page=2) take the sign of the count difference and assign zero to ties. The optical variables are number operators in polarization channels. The Gowdy effects use the two squared radii of commuting position coordinates, which already fluctuate in the oscillator vacuum. The choices of harmonics and geometric response are specific to the field model.

**Deduction for the reduced model.** Put $D_j=j(q_{j,c}^2+q_{j,s}^2)$ and compare $D_k\le D_{2k}$. A common nonzero gain cancels exactly, even if it varies between trials. This requires known relative gain within each comparison and access to both real components. On independent instantaneous vacuum pairs, $D_j$ is exponential with rate $t r_j$ because each raw position has variance $1/(2jt r_j)$. Thus

$$
 \Pr(D_k\le D_{2k})=\frac{r_k}{r_k+r_{2k}}
   =\frac12+\frac{3}{128k^2t^2}+O((kt)^{-4}).
$$

The smooth fraction $D_{2k}/(D_k+D_{2k})$ is the average of the sharp comparisons $zD_k\le (1-z)D_{2k}$ over uniform $z\in[0,1]$, away from the common zero. Integrating the corresponding exponential probabilities gives $1/2+1/(64k^2t^2)+O((kt)^{-4})$. If each frequency instead has a separate unknown gain $g_j$, its rate becomes $tr_j/g_j^2$ and relative errors of order $k^{-2}$ can imitate the signal.

There is also a direct robustness estimate. The complement of the joint vacuum projector on the four oscillators is bounded by their total number operator. On a translation-invariant input the sine and cosine occupations agree, each equal to $e_j/4$. The probability outside the joint vacuum is at most $(e_k+e_{2k})/2$. Projecting a purification onto that vacuum and taking its overlap with the original purification bounds the squared error in **any** binary probability by $(e_k+e_{2k})/2$. This uses the two-pure-state trace-distance formula, or [Fuchs and van de Graaf, Eq. (46)](https://arxiv.org/pdf/quant-ph/9712042#page=17) on their span. It needs no mode independence of the input. Consequently for $2K\le N$ a budget $E$ through $N$ bounds the sum of $k^p$ times these squared errors through $K$ by $(1+2^{-p})E/2$. Since $tD_j=X_{j,c}^2+X_{j,s}^2$, the identical scaled-prefix construction in [AREA-PHASE](AREA-PHASE.md) also matches all these comparisons. It does not match an unrestricted raw measurement with known absolute gain.

## Which adiabatic convention?

Write $\omega=kr$ and take the normalized oscillatory mode $v=(2W)^{-1/2}\exp(-i\int W\,dt)$. Its initial derivative is $v'=(-iW-W'/(2W))v$. The reference quadratic form in [AREA](AREA.md) uses $Y-bX$. With $W=\omega$ the following choices differ.

| Initial data | Shear in the dimensionless pair | Meaning |
|---|---|---|
| $v'=-i\omega v$ | $b=0$ | Ground state of the instantaneous scaled Hamiltonian |
| $v'=(-i\omega-\omega'/(2\omega))v$ | $b=-\omega'/(2k\omega)=1/(8k^3t^3r^2)$ | WKB data retaining the amplitude derivative |

[Bianchi, Ghelem and Hackl, Eqs. (95), (100)–(103), (106)](https://arxiv.org/pdf/2504.19164#page=9) give the amplitude, frequency expansion starting at $\omega$, and derivative prescription. [Elizaga Navascués, Mena Marugán and Thiemann, §V, Eqs. (5.1)–(5.6) and footnote 2](https://arxiv.org/pdf/1903.05695#page=16), [Class. Quantum Grav. **36**, 185010 (2019)](https://doi.org/10.1088/1361-6382/ab32af), instead start the iteration at $W^{(0)}=k$. Substituting $s=1/(4t^2)$ in their mode equation gives $W^{(2)}=\omega$, so their order-two data include the derivative in the second row. [Cortez et al., Eqs. (40)–(43)](https://arxiv.org/pdf/1202.6330#page=27), [Phys. Rev. D **86**, 104003 (2012)](https://doi.org/10.1103/PhysRevD.86.104003), illustrate how differentiating and then transforming even a zeroth-order ansatz changes its momentum data in a different cosmology. Giving the pair of initial data prevents an ambiguous use of “first order.”

The exponent $p$ in $\sum k^p e_k$ weights a mean occupation for each real oscillator. Junker and Schrohe's [Definition 3.2, Eq. (17)](https://arxiv.org/pdf/math-ph/0109010#page=11) imposes a Sobolev wavefront condition on the two-point distribution of a quasifree state. Their [Theorem 6.3](https://arxiv.org/pdf/math-ph/0109010#page=49) relates a particular Robertson–Walker construction to order $2n$ in that definition. [Gérard and Wrochna, Theorem 7.1](https://arxiv.org/pdf/1209.2604#page=21) characterize the microlocal spectrum condition in terms of transformed Cauchy-data kernels under their hypotheses. These are different regularity criteria. No equality of $p$ with an adiabatic order follows. [Junker and Schrohe (2002)](https://doi.org/10.1007/s000230200001) · [Gérard and Wrochna (2014)](https://doi.org/10.1007/s00220-013-1824-9).

### A check on the boundary using an exact solution

**Deduction.** For the Hankel mode in Eq. (4.6) above,
$P=(\pi x/2)|H_0^{(2)}(x)|^2$. The modulus expansion [NIST DLMF 10.18.17](https://dlmf.nist.gov/10.18#E17) at $\nu=0$ gives precisely the coefficients above. Using the [Hankel derivative expansions 10.17.11–12](https://dlmf.nist.gov/10.17#E11) for the derivative, and the exact moment identity $R=P'/(2k)$ with prime denoting $t$ differentiation, gives

$$
 rP-1=\frac{3}{16x^4}+O(x^{-6}),\qquad
 R=\frac{1}{8x^3}+O(x^{-5}).
$$

For this pure normalized mode $PQ-R^2=1$, so the [sheared excess](AREA.md#from-the-weyl-algebra-to-a-bounded-detector) satisfies

$$
 e(r,b)=\frac{(rP-1)^2+(R-bP)^2}{rP}.
$$

Thus the Hankel state has $e(r,0)\sim 1/(64x^6)$ and, in the second row of the table, $e(r,b)\sim 9/(256x^8)$. Even this explicit Hadamard example in the cited Gowdy convention has divergent instantaneous $p=5$ sum at every fixed positive time. This makes the reference dependence concrete. A one-state expansion cannot prove either the two-time lower bound for every history or an analogous sharp theorem for the sheared reference.

## Unknown states and distinguishability

There are several precedents for recovering geometry or a parameter of a metric from a quantum field.

* [Saravani, Aslanbeigi and Kempf, Eq. (10), Appendix C around (C8)](https://arxiv.org/pdf/1510.02725#page=2) recover metric components from the coincidence behavior of a scalar propagator. Their [Lorentzian argument](https://arxiv.org/pdf/1510.02725#page=10) uses the leading flat-space singularity. [Phys. Rev. D **93**, 045026 (2016)](https://doi.org/10.1103/PhysRevD.93.045026).
* [Perche and Martín-Martínez, Eq. (32)](https://arxiv.org/pdf/2111.12724#page=5), [Eq. (66)](https://arxiv.org/pdf/2111.12724#page=10) and [Appendix B](https://arxiv.org/pdf/2111.12724#page=16) discuss state independence of the singular part, detector correlations and a finite-difference reconstruction. Their argument compares a regular state-dependent term with a singular vacuum contribution. The power $2/(2-D)$ in their displayed formula also makes clear why it cannot simply be applied to a $1+1$ reduced wave equation. [Phys. Rev. D **105**, 066011 (2022)](https://doi.org/10.1103/PhysRevD.105.066011).
* [Downes et al., Eqs. (4.1)–(4.3)](https://arxiv.org/pdf/1611.05449#page=6) derive a quantum Cramér–Rao bound using a generator of changes in a metric parameter. [Tsang, Albarelli and Datta, Eq. (3.6) and Theorem 1](https://arxiv.org/pdf/1906.09871#page=3) treat nuisance parameters through local unbiasedness and tangent spaces. These results concern precision in a parameterized family. Here an adversary may choose unrelated states satisfying each candidate's budget. A finite-band obstruction can arise even when the restricted state is known exactly. [Downes et al. (2017)](https://doi.org/10.1103/PhysRevD.96.105004) · [Tsang et al. (2020)](https://doi.org/10.1103/PhysRevX.10.031023).

Keep three comparisons separate in this problem.

1. **Same calibrated current vector at two proposed labels.** [AREA](AREA.md#stronger-separation-statement-and-exact-threshold) excludes this for $p\ge3$, because the fixed-effect probabilities would have to agree. Below $3$ the massless reference is a common vector. The test concerns unknown states with an explicit ultraviolet promise.
2. **One history evaluated at different labels.** If $U(t,s_0)$ evolves a common initial vector, the sets to compare are the pullbacks $U(t,s_0)^{-1}\mathcal D_p^{\mathrm{slice}}(t)$. [AREA-PHASE, §1](AREA-PHASE.md) gives equality below $5$ and disjointness for $p\ge5$. The current vectors being compared can differ. Disjointness is a statement about domains of normalized states and does not mean orthogonality or inequivalent representations.
3. **One fixed experiment with finitely many copies.** Without a common numerical budget, [AREA's tail replacement](AREA.md#why-inference-has-no-uniform-finite-experiment) puts opposite-label vectors arbitrarily close, even with identical finite prefixes. The best equal-prior error for any fixed pair of pure states on $m$ copies is $(1-\sqrt{1-|\langle\psi,\phi\rangle|^{2m}})/2$, by the two-dimensional span and [Fuchs and van de Graaf, Proposition 1, Eq. (17)](https://arxiv.org/pdf/quant-ph/9712042#page=11). Taking arbitrarily close pairs forces worst-case error at least $1/2$ for every finite $m$. The argument does not assert a uniform error bound for a growing experiment under a fixed numerical budget.

## Finite information and the recovery rate

The natural comparison for exact probabilities is **optimal recovery**. [Donoho, §10, p. 255, Eq. (34)](https://web.stanford.edu/dept/statistics/cgi-bin/donoho/wp-content/uploads/2018/08/SEOR.pdf#page=18), [Ann. Statist. **22**, 238–270 (1994)](https://doi.org/10.1214/aos/1176325367), treats worst-case bounded errors and connects them to estimation in Gaussian noise. [Foucart and Liao, Lemma 2, Eq. (12)](https://arxiv.org/pdf/2401.11112#page=5) use indistinguishable inputs for a lower bound, with recovery from Euclidean-norm inaccuracies in [§3.2](https://arxiv.org/pdf/2401.11112#page=11). These are antecedents for the method. The admissible quantum data here have to be established separately.

**Deduction.** Let $\theta=t^{-2}$ and $a=\exp(-1/4)/64$. After subtracting the baseline and multiplying coordinate $k$ by $k^{p/2}$, the linear term in the cosine panel is $a\theta k^{p/2-2}$. Its squared direction norm, apart from $a^2$, is $W_N=\sum_{k\le N}k^{p-4}$. The detector bound controls the remaining state error in Euclidean norm by $\sqrt{E/8}$. Orthogonal projection therefore gives weights $k^{p-2}$ and a state error of order $\sqrt{E/W_N}$. The [curvature estimate and squeezed-prefix example in §2](AREA-PHASE.md) do the additional work needed for the nonlinear response and physical lower bound. In particular, arbitrary vectors in a Euclidean error ball need not come from allowed physical states.

For the lower example the **joint** first moments and full covariance agree because both prefixes are centered products with identical squeezing on the two real members and zero inter-mode correlations. [Banchi, Braunstein and Pirandola, discussion of Eqs. (1)–(2)](https://arxiv.org/pdf/1507.01941#page=1), [Phys. Rev. Lett. **115**, 260501 (2015)](https://doi.org/10.1103/PhysRevLett.115.260501), give the Gaussian determination by these moments. Equal single-mode covariances alone would not suffice for correlated inputs. Identical prefix states have identical tensor powers, and every decision using only that prefix has the same output law for the two inputs. Half the parameter separation lower-bounds worst-case absolute error, also in expectation for a randomized decision.

Here $N$ counts accessible harmonics. It does not count copies or samples. If $m_k$ independent binary trials are used for each $k$, on disjoint copies across harmonics, the variance of the **linear** estimate of $\theta$ is

$$
 \frac{1}{a^2 W_N^2}\sum_{k\le N}\frac{k^{2p-4}p_k(1-p_k)}{m_k}.
$$

This follows by independence. For $M=\sum m_k$, the continuous allocation $m_k\propto k^{p-2}$ minimizes the bound from $p_k(1-p_k)\le 1/4$ by Cauchy–Schwarz. Integer counts and copies shared across modes require separate treatment. These facts alone do not give a matching lower bound for a finite-shot experiment. The uniform loss in [AREA-PHASE](AREA-PHASE.md) is on $\theta$. On an unbounded area range the inverse $\theta\mapsto t$ has unbounded derivative near zero.

## Search scope

Seven Consensus searches returned 110 ranked entries with 109 distinct record IDs. I fetched 24 records for screening. The ranks below are local to each search. The primary texts and equations above support the comparisons. Further searches used arXiv full text, publisher records and the NIST special-function formulas.

| Search topic | Selected leads |
|---|---|
| Polarized Gowdy quantization and evolution | Corichi et al. [[1]](https://consensus.app/papers/corichi-cortez-quantum-gowdy-t-3-model-a-uniqueness-result/w:79ad2409-e8a4-4783-85ba-0a37f9c60d92/?utm_source=chatgpt), Cortez et al. [[2]](https://consensus.app/papers/cortez-marugán-uniqueness-of-the-fock-quantization-of-the-gowdy-t/w:a17aa12a-8c9f-4d5e-a105-ad2c7d922d8b/?utm_source=chatgpt), Torre [[5]](https://consensus.app/papers/torre-schrödinger-representation-for-the-polarized-gowdy/w:41e0299e-4cb5-4799-8e65-1e5554af2940/?utm_source=chatgpt), Niedermaier and Sedighi Jafari [[9]](https://consensus.app/papers/niedermaier-jafari-asymptotic-velocity-domination-in-quantized/w:60b23c88-3e59-4544-82c7-726a6743ffab/?utm_source=chatgpt) |
| WKB data and Hamiltonian diagonalization | Bianchi et al. [[1]](https://consensus.app/papers/bianchi-ghelem-adiabatic-vacua-from-linear-complex-structures/w:3626d592-9721-4a7b-87b2-2d17829b2613/?utm_source=chatgpt), Elizaga Navascués et al. [[6]](https://consensus.app/papers/navascués-marugán-hamiltonian-diagonalization-in-hybrid-quantum/w:bd570697-ccb1-498a-88f8-01934bf34d4e/?utm_source=chatgpt) |
| Hadamard and ultraviolet asymptotics | Banerjee and Niedermaier [[6]](https://consensus.app/papers/banerjee-niedermaier-states-of-low-energy-on-bianchi-i-spacetimes/w:f210eb64-6a5a-4450-b432-0bc09c06d891/?utm_source=chatgpt) |
| Geometry from field correlations | Perche and Martín-Martínez [[4]](https://consensus.app/papers/perche-martínmartínez-geometry-of-spacetime-from-quantum-measurements/w:2e0a8246-a447-46da-b9e0-c2099e55d121/?utm_source=chatgpt), Saravani et al. [[7]](https://consensus.app/papers/saravani-aslanbeigi-spacetime-curvature-in-terms-of-scalar-field/w:5a25d704-fc53-4463-a2d5-c5f347c711fe/?utm_source=chatgpt) |
| Minimax estimation and optimal recovery | Donoho [[4]](https://consensus.app/papers/donoho-statistical-estimation-and-optimal-recovery/w:3aaa1c27-111f-4c2b-ba2d-1667f93ca5fc/?utm_source=chatgpt) |
| Periodogram comparisons | Zhang and Tu [[2]](https://consensus.app/papers/zhang-tu-tests-for-comparing-time‐invariant-and/w:daea0016-1e04-4dd1-976a-4d7f82c4e2b6/?utm_source=chatgpt) |
| Relative calibration of homodyne quadrature measurements | No close Gowdy comparison identified in this set |

I found no direct match in the examined sources for the combined weighted-domain thresholds, bounded comparison on the two raw harmonic pairs, and finite-band recovery analysis. The signal coefficient, Fourier-power ratio law, Gaussian-state determination and optimal-recovery argument all have precedents. This search establishes no priority claim.

## Addendum on canonical momentum and measurement design

The original momentum is a physical input to the [dilation test](../../papers/areal-time/paper/momentum.tex). The shift by half the field occurs explicitly in [Corichi, Cortez and Mena Marugán, Eq. (3.9)](https://arxiv.org/pdf/gr-qc/0603006#page=7). After scaling, a spatially constant linear change of momentum remains compatible with the quantization conditions in [Cortez, Mena Marugán and Velhinho, PDF p. 9](https://arxiv.org/pdf/gr-qc/0702117#page=9). Unitary equivalence of representations does not specify which of these measurements an apparatus supplies.

* [Kruczenski, Oxman and Zaldarriaga, Eq. (5)](https://arxiv.org/pdf/gr-qc/9403024#page=4) use the symmetrized position–momentum product as the generator of squeezing. A dilation and the canonical shift themselves are established constructions.
* [Agulló, Bonga and Ribes-Metidieri, PDF p. 9](https://arxiv.org/pdf/2203.07066#page=9) discuss reference dependence of squeezing in cosmology. [Corichi and Cortez, Eq. (2.7)](https://arxiv.org/pdf/2611.21426#page=5) connect the symmetrized covariance of a vacuum to its compatible phase-space metric. These motivate keeping the choice of vacuum and choice of measured canonical pair separate.
* [Piotrak et al.](https://arxiv.org/pdf/2507.12228#page=1) compare quantum Fisher information and that of power-spectrum data in a specified cosmological state family. A local precision advantage there need not imply uniform identifiability under unknown preparation and calibration.
* [Massart](https://doi.org/10.1214/aop/1176990746) supplies the empirical distribution bound in the many-preparation argument. The localized uncertainty estimate, quantile choice, feasibility constraint and minimax interpretation are deductions in the draft.

In a separate Consensus check I ran three searches covering dilation measurements in cosmology, squeezing-generator measurements, and Gowdy momentum transformations. They returned 30 records with 30 distinct IDs within this addendum. I fetched six records. The local ranks in those searches were Agulló et al. [[1]](https://consensus.app/papers/agulló-bonga-does-inflation-squeeze-cosmological-perturbations/w:58c0bdbc-2a53-4126-9e26-970d44b5421c/?utm_source=chatgpt) and Piotrak et al. [[7]](https://consensus.app/papers/piotrak-colas-quantum-estimation-of-cosmological-parameters/w:2ad0cd6e-05a0-47c8-9db8-5f735c0a5fb2/?utm_source=chatgpt) in the first, Corichi and Cortez [[4]](https://consensus.app/papers/corichi-cortez-geometry-of-squeezed-states-the-phasespace-metric/w:861a5b06-f032-4445-8e23-9504d416d964/?utm_source=chatgpt) in the second, and Niedermaier and Sedighi Jafari [[1]](https://consensus.app/papers/niedermaier-jafari-asymptotic-velocity-domination-in-quantized/w:60b23c88-3e59-4544-82c7-726a6743ffab/?utm_source=chatgpt), Corichi et al. [[2]](https://consensus.app/papers/corichi-cortez-quantum-gowdy-t3-model-a-unitary-description/w:970243b2-2109-4ac0-b010-ba5ffe3de730/?utm_source=chatgpt) and the Fock uniqueness result [[7]](https://consensus.app/papers/corichi-cortez-quantum-gowdy-t-3-model-a-uniqueness-result/w:79ad2409-e8a4-4783-85ba-0a37f9c60d92/?utm_source=chatgpt) in the third. I checked the specific claims above against the linked preprints. The review is bounded. I did not find the same three critical weights for the same measurement classes, and this does not establish priority.

## Coherent meter comparison

The idea of weakly coupling one pointer to an ensemble average predates this draft. See [Tollaksen and Aharonov, Eq. (2.8) and the discussion following it](https://arxiv.org/pdf/quant-ph/0607208#page=6). [Poulin](https://arxiv.org/pdf/quant-ph/0403212#page=7) treats disturbance under coarse measurement of macroscopic observables. [Chen and Yang](https://arxiv.org/abs/2506.09436) include preparation, controls and final measurement in their energy account. Section 12 of the [draft](../../papers/areal-time/paper/areal-time.pdf) counts the expected increase of the scaled field Hamiltonian under balanced controlled dilations. Its lower bound depends on discarding each used doublet and the restriction on interaction blocks.

Two follow-up searches in Consensus on weak ensemble measurements and energy-constrained sequential metrology returned ten results each. I fetched [Chen and Yang, result 3](https://consensus.app/papers/chen-yang-optimal-quantum-metrology-under-energy-constraints/w:38d1db26-81a4-40b8-b4d3-ecf0e8a5ed2d/?utm_source=chatgpt) and checked the resource definition against the primary preprint. These comparisons do not establish priority.

## Entangled inputs and number cutoffs

The occupation cutoff in the [draft](../../papers/areal-time/paper/areal-time.pdf) depends on the actual scheduled weights. It is a device in the risk proof. The apparatus never measures occupations in the unknown vacuum.

* [Mele et al., Eq. (21) and the following cutoff](https://arxiv.org/pdf/2405.01431#page=10) bound the occupation of a state and use a finite-dimensional approximation in learning a bosonic state.
* [Becker et al.](https://arxiv.org/pdf/2211.07578#page=1) discuss simultaneous truncation of states and observables and require control of higher moments for polynomial observables. The parameter loss here is bounded even if the untruncated generator variance diverges.
* [Navarro and Zambrano](https://arxiv.org/pdf/2606.31913#page=2) use a conditional description of successive states in certification. Our source supplies one joint state before the reader chooses a schedule. A feedback source that sees the schedule would change the model.

Consensus returned ten papers each on correlated state estimation and on energy-constrained bosonic learning. Fetched results were Navarro and Zambrano [[2]](https://consensus.app/papers/navarro-zambrano-certifying-quantum-states-without-independence/w:d8da5c74-2081-41e3-9a8a-65f79e36d851/?utm_source=chatgpt) from the former and Mele et al. [[2]](https://consensus.app/papers/mele-mele-learning-quantum-states-of-continuousvariable/w:0a14f9a5-ad22-440f-9320-186ea84dcaa7/?utm_source=chatgpt) and Becker et al. [[4]](https://consensus.app/papers/becker-datta-classical-shadow-tomography-for-continuous/w:66e89eca-bc1d-40c7-998f-f1cd3721412d/?utm_source=chatgpt) from the latter. Claims were checked against the primary preprints.

### Adaptive records

For finite classical records the quantity lost in the block proof equals the Petz divergence of the two direct sums of unnormalized pure states for the function $(t-1)^2/(2(t+1))$. See the spectral formula in [Hiai, Mosonyi, Petz and Bény, Eq. (2.6)](https://arxiv.org/pdf/1008.2529#page=6). The use of this quantity here is to weigh an incremental cost under either actual request law. The draft proves the needed identities directly, including the risk comparison after refinement. A separate Consensus search on quantum divergences returned ten nearby papers. The primary equation supplied the attribution.

### Shared errors at fixed bandwidth

The reduction in Section 13 of the draft has three logically separate parts.

* [Foucart and Liao](https://arxiv.org/abs/2111.02601) examine deterministic optimal recovery with bounded observation errors. Their framework helps distinguish a hard cost cutoff from a bound on its mean.
* The affine upper bound on loss under a moment constraint is classical. Compare [Bertsimas and Popescu, Section 2](https://web.mit.edu/~dbertsim/www/papers/ioana/Optimal-inequalities-in-probability-theory-A-convex-optimization-approach-SIAM15.pdf), and more directly [Blanchet and Murthy, Eq. (9)](https://arxiv.org/pdf/1604.01446#page=7) with a point mass as the reference measure. The manuscript gives the elementary two-point proof.
* The physics step requires both the common pure Gaussian lower experiments and an upper experiment whose output cost is bounded uniformly over arbitrary joint states. The latter uses commuting dilation generators, conditional field moments and independent pointer noise. The calculation of the exact risk on the instantaneous interval also uses the shape of the Gowdy rapidity curve. The preceding statistical work alone would not yield those conclusions.

Consensus searches on optimal recovery, moment inequalities, correlated metrology and transport each returned ten results. Relevant fetched results include Foucart and Liao [[1]](https://consensus.app/papers/foucart-liao-optimal-recovery-from-inaccurate-data-in-hilbert/w:45da9afe-b6f8-4be6-b2e3-83a9da01aced/?utm_source=chatgpt), Bertsimas and Popescu [[2]](https://consensus.app/papers/bertsimas-popescu-optimal-inequalities-in-probability-theory-a/w:e31c2bcd-89a3-4f7b-9ce4-8c89f8dfeb86/?utm_source=chatgpt) and Blanchet and Murthy [[1]](https://consensus.app/papers/blanchet-murthy-quantifying-distributional-model-risk-via-optimal/w:39c1c7e8-ad6c-49db-ace4-e1e1559000a5/?utm_source=chatgpt). These comparisons are bounded and do not establish priority.

### Radial bounds for groups of doublets

The reciprocal-power estimate uses the standard Euclidean Hardy constant, recalled in [Hoffmann-Ostenhof et al., Eq. (1.2)](https://arxiv.org/pdf/math/0608299#page=1). Here the dimension is $2M$ for $M$ real doublets.

The collective packets are affine coherent states in the squared-radius variable. Compare [Gazeau and Murenzi, Eq. (3.12)](https://arxiv.org/pdf/1512.08274#page=6) for the resolution of identity and [Holighaus et al., Eq. (6)](https://arxiv.org/pdf/1906.00738#page=3) for the Cauchy wavelet family. The packet family and underlying transform are established. The calculation to check in Appendix B is the cost bound for an arbitrary correlated input after converting the radial moments back to the field energy.

Consensus returned ten results each on affine wavelets, squeezing estimation and Hardy inequalities. The wavelet query led to Holighaus et al. [[1]](https://consensus.app/papers/holighaus-koliander-characterization-of-analytic-wavelet-transforms/w:87b96b0e-2643-489e-be4f-7ec9d64b236f/?utm_source=chatgpt). The primary formulas above anchor the comparison. None of these searches rules out earlier uses of the same estimator.

### Clock readings and conditioning

The auxiliary record in Section 15 tests the accuracy of the field estimate. [Höhn, Smith and Lock, Eqs. (35)–(37)](https://arxiv.org/pdf/1912.00033#page=17) derive conditional states and equations of motion within a constrained description. [Chataignier et al., Sec. VI B 4](https://arxiv.org/pdf/2409.06479) discuss the extra issues in applying a probability prescription to a periodic clock. Our finite register assumes an ordinary joint Born law and an external score. A conditional state at an arbitrary record need not belong to an orbit of the same initial field state.

The distinction between average and subgroup loss is well established in statistics, including [Soma et al.](https://arxiv.org/abs/2212.13669). Conditioning a nonnegative mean bound at probability $q$ costs at most $1/q$. The additional issues here are exact attainability by a reference filler state, the two-pair reduction using the physical cost, and a heating comparison under the zero-cost input alone.

Consensus returned ten results per query on conditional quantum clocks, relational time in gravity and risk on subsets. Relevant fetched entries include Höhn et al. [[7]](https://consensus.app/papers/höhn-smith-trinity-of-relational-quantum-dynamics/w:4e110633-741a-474c-9fb3-b14ee88b635c/?utm_source=chatgpt), Chataignier et al. [[1]](https://consensus.app/papers/chataignier-höhn-relational-dynamics-with-periodic-clocks/w:b4ccfa6f-4a3e-4355-9f80-aa77c779137b/?utm_source=chatgpt) and Soma et al. [[4]](https://consensus.app/papers/soma-gatmiry-nearoptimal-algorithms-for-group-distributionally/w:8bac4e84-b10b-4d3f-8e70-7606628b33eb/?utm_source=chatgpt).
