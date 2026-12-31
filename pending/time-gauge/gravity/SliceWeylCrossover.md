# A six-carrier clock at finite observation time

Import `SliceWeylCrossover` in `ADM.Slice.Tidal.Fock.Crossover`. The model uses the free, two-polarization, radiative torus flow of `SliceWeylFock`. The two branches of `state R` are equal-amplitude kets for `Reserve.encode R 0` and `Reserve.encode R first`. Here `first` is one quantum of the unit wave along axis 0, in polarization 0. Both branches satisfy the exact translation constraint. The count includes six reserve quanta in each branch. The rank-one yes effect `detector R` projects back onto the preparation. The preparation and detector depend on \(R\), and stay fixed throughout an experiment.

For \(R>1\) their energies are \(6R\) and \(6R+1+\delta_R\), with \(\delta_R=\sqrt{R^2+1}-R>0\) and \(R\delta_R\to1/2\). `probability_real` proves the exact yes probability
\[
 p_R(t)=\tfrac12\big(1+\cos((1+\delta_R)t)\big).
\]
The baseline \(6R\) cancels in the measurement. It is a real energy cost of both branches.

## Near-resonant Fourier response

Write \(D(u)=\int_0^1e^{ius}\,ds=e^{iu/2}\operatorname{sinc}(u/2)\), with \(\operatorname{sinc}(v)=\sin(v)/v\) and value one at zero. The probing exponential in `Line.coefficient` is \(e^{+it}\). For \(T>0\), `line_exact` and `remainder` give
\[
 L_R(T)=\frac1T\int_0^T e^{it}p_R(t)\,dt
 =\tfrac12 D(T)+\tfrac14D((2+\delta_R)T)+\tfrac14D(-\delta_R T),
 \qquad
 |L_R(T)-\tfrac14D(-\delta_R T)|\le \frac{5}{4T}.
\]

As \(R,T\to\infty\), `finite_ratio` and `finite_sinc` show that \(T/R\to\alpha\) finite gives
\[
 L_R(T)\longrightarrow \tfrac14D(-\alpha/2)
 =\tfrac14 e^{-i\alpha/4}\operatorname{sinc}(\alpha/4).
\]
At \(\alpha=4\pi\) the limit vanishes (`first_zero`). For \(R/T\to0\) it also vanishes (`long_ratio`). The sharper `full_iff` needs no prior limit of the ratio. Full contrast \(|L_R(T)|\to 1/4\) holds exactly when \(T/R\to0\). This follows from \(|D(u)|<1\) away from zero, decay for large \(|u|\), and compactness on intermediate annuli.

The iterated limits differ. Sending \(T\) to infinity first gives zero. Sending \(R\) to infinity at fixed positive \(T\) first and then taking long observations gives \(1/4\) (`fixed_reserve`, `fixed_duration`, `unequal_limits`). Thus this free radiative construction approximates the unit-frequency return signal on increasingly long windows at an increasing energy cost. It does not produce an exact unit spectral gap at finite \(R\) and uses no Hilbert-space limiting preparation.
