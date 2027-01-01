# Reading a local clock from one neutral transition

Import `TorusRead` in the namespace `ADM.Quantum.TorusRead`. For a
norm-continuous self-adjoint Hamiltonian path `B` on the closed neutral
space, let \(p,q\) be distinct normalized neutral occupation kets and
\(w=\langle p,H(s)q\rangle\ne0\). The entry is taken at the known
preparation scale \(s\). Use
\[
 \kappa=(-4/c)/d^2,\qquad c\ne0,\quad d>0
\]
with \(d\) the supplied unit. The propagator convention is
\(\partial_t U(s,t)=-i\kappa H(t)U(s,t)\).

## A fixed preparation and effect

`clock s B hc hd hμ hν hμν hne` constructs a `Protocol`. Here `hμ` and
`hν` certify zero momentum and `hμν` separates the occupations. The yes/no
effect is the self-adjoint projection \(x\mapsto\langle p,x\rangle p\).
`expectation`, `read_mem` and `read_derivative` verify its expectation,
probability bounds and derivative.

Choose \(\zeta=1\) when \(|\mathrm{Re}\,w|\le|\mathrm{Im}\,w|\), otherwise
\(\zeta=i\). Prepare \(x=(p+\zeta q)/\sqrt 2\) once per trial. The probability
\(P(t)=|\langle p,U(s,t)x\rangle|^2\) has
\[
 P(s)=1/2,\qquad v=P'(s)=\kappa\,\mathrm{Im}(\zeta w),\qquad
 2v^2\ge\kappa^2 |w|^2>0 .
\]
The two choices read the imaginary and real quadratures respectively.
The sign includes the sign of \(c\). The launch ket \(q\) on its own is
dark at \(s\). `dark` proves the zero value and slope and the positive
two-sided limit of \(P_q(t)/(t-s)^2\), equal to \(\kappa^2|w|^2\).

## A common interval and common calibration

`Protocol.local_clock` gives a closed interval \(J=[s-r,s+r]\), \(r>0\).
`Protocol.common` assumes convergence of the Hamiltonians in uniform
operator norm on a closed interval containing \(s\) in its interior.
It uses `Path.uniform_graph` on the joint filter of moving time and
increasing cutoff. One \(J\) works for the reference and all sufficiently
accurate paths with the same phase and projection. The `Ramp` predicate
gives \(|P'(u)-v|<|v|/2\) on \(J\). Thus `Ramp.increasing` applies for
positive \(v\), `Ramp.decreasing` for negative \(v\), and
\[
 |P(t)-P(u)|\ge (|v|/2)|t-u|
\]
for all \(u,t\in J\). The radius is existential and can depend on the
path. A global monotone readout is not asserted.

`Ramp.decode` is the explicit continuous extension
\[
 T(y)=\inf_{u\in J}\left(u+\frac{|y-P(u)|}{|v|/2}\right).
\]
It recovers \(t\) exactly from the ideal frequency \(P(t)\). The output
is defined even for frequencies outside the calibrated range. Such an
output need not itself lie in \(J\).

## Repeated preparations and finite cutoff error

The probability model `sample p N` is an explicit product of \(N>0\)
Bernoulli bits. It assumes independent repetitions at the same true time,
with identical preparation and readout. `Ramp.risk` only needs the correct
marginals and pairwise independence. The model does not describe repeated
projective measurements on one evolving specimen.

Let the actual Hamiltonian differ from the reference by at most \(\delta\)
in operator norm throughout \(J\). The Duhamel bound gives a probability
bias at most \(2|\kappa|\delta r\). `Protocol.cutoff` proves, using the
same reference decoder and the empirical frequency \(Y_N\),
\[
 \Pr\!\left\{|t-T(Y_N)|>
       \frac{2|\kappa|\delta r+\epsilon}{|v|/2}\right\}
 \le\frac{1}{4N\epsilon^2}.
\]
For any desired time tolerance \(\eta>0\), `Protocol.reliable` yields one
cutoff threshold above which
\[
 \Pr\{|t-T(Y_N)|>\eta\}\le \frac{4}{N(v\eta)^2}
\]
uniformly in \(t\in J\) and \(N>0\). The threshold can depend on
\(\eta\). This identifies a local reading of an already chosen scale
parameter given a calibrated Hamiltonian, a preparation time and a
nonzero physical transition. The theorem does not select that parameter
or prove that a particular gravitational transition is nonzero. The
[continuum wave calculation](TorusSignal.md) supplies an explicit
application. `stable_readout` also accepts arbitrary normalized input
and target vectors given a nonzero probability derivative.
