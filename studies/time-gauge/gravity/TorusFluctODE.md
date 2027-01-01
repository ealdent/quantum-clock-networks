# Reading time from one even shear mode

Import `TorusFluctODE` and use `ADM.Quantum.Osgood.Fluct`. Fix real \(a\) and a finite time window \([-T,T]\). For every fixed pair \(n,m\), `Approx.uniform` and `Approx.uniform_deriv` give convergence of the entry and its time derivative, uniformly on the entire window as \(h\downarrow0\). The imaginary part of the first off-diagonal entry distinguishes times on a smaller, explicit interval for each sufficiently small positive \(h\).

## What the model must supply

The intended entry is \(R_h(n,m,t)=\langle\psi_h(t),E_{2n,2m}\psi_h(t)\rangle\). The proof works directly with the complex numbers `R h n m t`. The three fields of `Approx a T R` require the following.

1. For every \(h>0\) and all \(n,m\), \(|R_h(n,m,t)|\le 1\) on the window.
2. At zero time only the \(00\) entry is one. All others vanish.
3. For each fixed \(n,m\) and every \(\varepsilon>0\), all sufficiently small positive \(h\) give an ordinary time derivative at every \(|t|\le T\), including both endpoints, with error at most \(\varepsilon\) from the right side below.

Writing \(\lambda(t)=a e^{-3t}\), \(b_n=\sqrt{(2n+1)(2n+2)}/2\), \(d_0=0\) and \(d_{n+1}=b_n\), the right side at \(X_{ij}=R_h(i,j,t)\) is
\[
 i\lambda(t)\big[(2n-2m)X_{nm}
 -b_n X_{n+1,m}-d_n X_{n-1,m}
 +b_m X_{n,m+1}+d_m X_{n,m-1}\big].
\]
At index zero the lowering coefficient vanishes. The threshold for \(h\) may depend on the indices and tolerance. No matrix norm bound on the residual or rate in \(h\) is assumed. Deriving these three fields for a specific Hamiltonian and physical initial state is a separate step.

## The limit

Set
\[
 x=\frac{a(1-e^{-3t})}{3},\qquad w(x)=\frac{ix}{1+ix},\qquad
 c_0=1,\qquad c_{n+1}=c_n\sqrt{\frac{2n+1}{2n+2}}.
\]
Then `solution a n m t` is
\[
 S_{nm}(t)=\frac{c_n c_m\,\overline{w(x)}^{\,n} w(x)^m}{\sqrt{1+x^2}}.
\]
`solution_deriv` checks the equation exactly, using \(x'=\lambda(t)\), \(w'=i(1-w)^2\), \(b_n c_{n+1}=(n+\tfrac12)c_n\) and \(d_n c_{n-1}=nc_n\). Working with powers avoids dividing by \(w(0)=0\). `solution_unique` gives uniqueness among exact solutions bounded entrywise by one with the stated initial data.

The two lowest readings are
\[
 S_{00}(t)=(1+x^2)^{-1/2},\qquad
 S_{01}(t)=\frac{b_0 w(x)}{\sqrt{1+x^2}},\qquad
 \operatorname{Im}S_{01}(t)=\frac{b_0 x}{(1+x^2)^{3/2}},
 \qquad b_0=\frac1{\sqrt2}.
\]
The formal uniform convergence statements are `Approx.tendstoUniformlyOn` and `Approx.tendstoUniformlyOn_deriv`. The stronger witness form `Approx.uniform_deriv` also supplies the derivative at every point of the window.

## Why distant entries cannot spoil the limit

`Approx.compare` applies to two approximate solutions with the same inputs. Their difference starts at zero, is bounded by two, and has vanishing residual by linearity. Write \(p=n+m\) and \(K=1+4|a|e^{3T}\). If the difference at the five entries in one equation has magnitude at most \(D\), `rhs_bound` bounds the difference of the right sides by \(K(p+1)D\).

Suppose the errors are uniformly small at a set of starting times \(u\). For any fixed depth \(k\) and tolerance \(\eta>0\), `Comparison.substitute` bounds the error at \(t\), for sufficiently small \(h\), by
\[
 \eta+M_{p,k}(|t-u|),\qquad
 M_{p,k}(s)=2\binom{p+k}{k}(Ks)^k,\qquad |t-u|\le1.
\]
Indeed \(M_{p,0}=2\) and \(M'_{p,k+1}=K(p+1)M_{p+1,k}\). Each substitution uses just the five lower-depth estimates and the current residual. `Comparison.step` applies a derivative comparison on the line segment from \(u\) to \(t\) in either direction. Only finitely many conditions on \(h\) are intersected for each fixed depth.

For \(0\le s\le1/(4K)\), `Comparison.geometric` gives \(M_{p,k}(s)\le2^{p+1}2^{-k}\). Choose the depth first, then take \(h\) small. `Comparison.extend` expands the controlled interval by \(1/(4K)\) on both sides. `Comparison.global` repeats this finitely many times to cover \([-T,T]\). Applying the row bound once more gives convergence of the derivatives. These statements give no uniformity as \(n+m\) grows with \(1/h\).

## A fixed interval for the real-valued reading

Let \(a\ne0\), \(T>0\), and define
\[
 \tau=\min\left(T,\frac{1}{24(1+|a|)}\right).
\]
On \(|t|\le\tau\), `clock_bounds` gives \(e^{-3t}\ge7/8\) and \(|x|\le1/8\). The exact reading has derivative
\[
 \frac{d}{dt}\operatorname{Im}S_{01}(t)
 =b_0 a e^{-3t}\frac{1-2x^2}{(1+x^2)^{5/2}}.
\]
Its absolute value is at least \(3|a|b_0/4\). Uniform derivative convergence leaves at least \(|a|b_0/2\) for the approximate reading. The real mean value theorem then gives `Approx.separation_on` for all sufficiently small \(h>0\), simultaneously for all \(s,t\in[-\tau,\tau]\),
\[
 \left|\operatorname{Im}R_h(0,1,t)-\operatorname{Im}R_h(0,1,s)\right|
 \ \ge\ \frac{|a|}{2\sqrt2}|t-s|.
\]
`Approx.injective` states injectivity on that interval. The exact derivative vanishes at \(|x|=1/\sqrt2\), so convergence on an arbitrary finite window alone would not justify a positive separation constant there.
