# Ordered joint preparations without a fixed gravitational reading

For \(\Lambda=0\), let \(u\) obey Stationary.Critical, so its value and first scalar derivative vanish at the chosen zero background. Work on the existing GravStationary.Test algebra, including its integrated gravitational Chern–Simons label \(\theta\). All results below are in ADM.Quantum.GravStationary.Ordered.

**Classification.** [states](GravOrderedStates.lean) says exactly that a complex-linear amplitude \(J\) solves both families of constraints, is positive on every pointwise nonnegative test and takes the unit to one iff
\[
 J(p)=\int_{[0,\infty)\times\mathbb R}
      G_{w,\sqrt s}(p)\,d\mu(s,w)
     =\int (\Omega p)(s,w)\,d\mu(s,w).
\]
Here \(\Omega\) is the existing universal polynomial map and \(G\) the stationary Gaussian amplitude. The law \(\mu\) is a Borel probability, and every \(w^j s^m\) is absolutely integrable. This allows correlations and an atom at \(s=0\). The theorem representation also covers the unnormalized cone. By mixture_eq_iff the tests identify exactly all mixed moments. Uniqueness of the law does not follow.

**Why order descends.** Write \(V_N=N^{-1}\sum_{i<N} C_{e_i}^2\) for the squared half-density probes using the orthonormal sine family, with \(N=n+1\). [substitute_at](GravOrderedSection.lean) realizes \(P(V_N,\theta)\) on actual configurations. Its polynomial image on \(s^m w^j\) is exactly
\[
 \left(\prod_{k=0}^{m-1}(1+2k/N)\right)s^m w^j .
\]
[The recurrence](GravOrderedEmpirical.lean) follows by Gaussian integration by parts and the radial derivative of the homogeneous power. Since the coefficient tends to one for each fixed \(m\), [ordered](GravOrderedPositive.lean) transfers positivity through the universal factorization without assuming any topology on \(J\). The canonical linear section need not preserve order.

**Measure construction.** [haviland](GravOrderedMeasure.lean) extends the positive real functional on polynomials to polynomially dominated functions, then represents the restriction to continuous compact tests. For \(P\ge0\) and \(\rho(s,w)=s+w^2\) the compact approximants
\(\max(0,P-P\rho/(k+1))\)
increase to \(P\), with integrated deficit bounded by \(L(P\rho)/(k+1)\). First proving integrability in this step avoids presupposing moment bounds on the new measure. Every real polynomial is a difference of nonnegative ones. [OnPlane.represent](GravOrderedMoments.lean) recovers the complex functional.

**What is sharp.** [quadratic_relation and sharp_iff](GravOrderedSupport.lean) detect polynomial support relations by zero squared values in the *quotient*. In particular the original sharp-\(w_0\) condition is equivalent to \(w=w_0\) almost surely for every representation. [exposed](GravOrderedExposed.lean) singles out each Gaussian pair \((s_0,w_0)\) by the canonical test for \((s-s_0)^2+(w-w_0)^2\). The sign is on ordered amplitudes. [extreme_iff](GravOrderedExtreme.lean) proves these are exactly the normalized extreme rays of the ordered joint cone. Indeed any measurable split of a representing law gives two positive joint summands. If every summand is proportional, each coordinate agrees almost surely with its mean. This uses two tests and requires no determinacy theorem.

Thus uncertainty across the variance and gravitational labels here is classical mixing of fixed-pair preparations. This is a statement about ordered linear amplitudes on the specified stationary domain. It neither identifies square positivity with pointwise order in two variables nor classifies vectors in every physical Hilbert representation. It supplies no dynamics or preference for a clock.
