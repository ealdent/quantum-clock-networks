# When the reduced equations imply the full Einstein equations

Import `TorusMetricSmooth` and open `ADM.Quantum.TorusAtlas`. Work on the
[nonlinear torus chart](TorusAtlas.md), with both polarizations and standing
quadratures at every nonzero frequency, and the five constant shear pairs.
Take a member `u : Atlas s c` and a point `d` of its ball. All scalar fields
vanish and \(\Lambda=3c^2/16>0\). All statements here are classical.

**At a neutral point there is a unique smooth instantaneous evolution**
in the gauge below. It is determined by the reduced Hamilton equations
together with the differentiated constraints. Along a smooth curve of
vacuum data the latter are automatic. Thus at such a point the reduced
equations are equivalent to *both* Einstein evolution equations. This
addresses the components left untested by a transverse, trace-free (TT)
projection. A positive time of existence is a separate question.

## The scale is a local clock in this gauge

Write \(q=e^{2r}Q\), \(Q=\delta+h\), \(P=\pi-c\,dV\) and use flat TT
conditions on \(h\). Then \(r=\frac12\log(\mathrm{tr}_\delta q/3)\)
pointwise. Set
\[
 B=\frac{e^{-r}}{\sqrt{\det Q}}\big(2 Q P Q-(Q:P)Q\big).
\]
At unit clock speed the unknown lapse and shift solve
\[
 A=N[-cQ/2+B]+\mathcal L_XQ-2Q\quad\text{TT},\qquad \int X=0 .
\]
`gauge_exists` applies the [lapse estimate](TorusLapse.md) on the original
ball. `TorusMetricBudget` bounds the actual normalized drift in that
estimate using the same smallness inequalities as the nonlinear constraint
solve. No second smallness condition is imposed on individual solutions.
For `b : Gauge u` write \(N_*=b.N(d),X_*=b.\mathrm{shift}(d)\).
`Gauge.lapse_shift` proves that *every smooth* choice preserving this metric
condition at speed \(\alpha\) has
\[
 N=\alpha N_*,\qquad X=\alpha X_*+\text{constant}.
\]
Conversely every such choice preserves the condition. If \(N\ne0\) as a
field, then \(\alpha\ne0\) and \(\alpha c N(x)<0\) everywhere (`Atlas.clock`).
The mean-zero convention removes the residual time-dependent translation
of the spatial coordinates. This clock uses a chosen flat marking of the
torus. The result gives no global slicing statement.

## What the Hamiltonian measures

Let \(F\) synthesize TT tensors from the physical wave coefficients and
shears, so \(h=F(x_0)\) and \(e^{2r}P=F(p_0)\) plus a TT-orthogonal term.
Use the spatially averaged contraction \(\langle\, ,\,\rangle\).
Write \(A_*=b.\mathrm{speed}(d)\), \(T_*=b.\mathrm{momentum}(d)\).
The latter is the [Euler derivative with its Hamiltonian sign](TorusForce.md),
holding the lapse and shift fixed and using the shifted momentum \(P\).
The physical rate of \(\pi\) includes the derivative of \(c\,dV(q)\).
For arbitrary chart variations \(x,p\), `Gauge.hamilton` gives
\[
 \langle F(p),A_*\rangle-
 \langle F(x),e^{2r}T_*+2F(p_0)\rangle
 = -\frac4c\,D H(d)[0,x,p].
\]
Here \(H=u.H\) and \(-4H/c\) is the generator in \(r\). The term
\(2F(p_0)\) comes from differentiating the scale factor in the momentum.
The proof differentiates the constrained generator along chart variations,
uses the pullback of the one-form, and keeps the residual momentum charge
until it pairs with the mean-zero shift. This identity holds even off the
neutral set.

## How the missing components are recovered

`Reduced u d A T` says that \(A\) is TT and that the preceding two
pairings, tested separately on each shear and each single standing mode,
give the reduced rates. Alone, these determine only the TT part of \(T\).
At a neutral point the constraints vanish. `Linearized` requires
\[
 \langle T,\mathrm{motion}(M,U)\rangle
 =\langle \mathrm{normalForce}(M,U),\,2q+e^{2r} A\rangle
\]
for all smooth lapses and shifts. The bracket gives this identity for the
actual ADM vector. For another candidate, completeness first gives
\(A=A_*\). Subtraction now makes \(T-T_*\) orthogonal to every gauge
motion and to the TT tests. The [test decomposition](TorusSplit.md)
forces the smooth symmetric residual to vanish. This is the nontrivial
implication in `Gauge.equivalence`. `Atlas.unique_rates` includes existence.

`Gauge.full_iff` takes any germ of smooth vacuum data through this point
with pointwise derivatives \(\dot q=2q+e^{2r}A,\ \dot P=T\). It requires
joint smoothness in the curve parameter and position at the tested
slice. Differentiation of the constraints gives `Linearized`. Hence
\[
 \mathrm{Reduced}(A,T)
 \iff \dot q=\mathrm{motion}(N_*,X_*),\
       \dot P=\mathrm{normalForce}(N_*,X_*).
\]
Only the tested slice must belong to the exponential chart. The statement
allows arbitrary smooth symmetric rates and does not presume the velocity
is bounded in the original coordinate norm. A finite wave truncation
generally misses some of the TT tests. The missing sum-frequency force
in [TorusHamilton](TorusHamilton.md) is one explicit example.

`Gauge.speed_jets`, `lapse_jets` and `shift_jets` concern finite **inputs**
to the infinite-field solution. `Gauge.metric_smooth` and `force_smooth`
concern sections of the output. The separate [recomputed-rate theorem](TorusSmooth.md)
combines input and output truncation in a single net.
