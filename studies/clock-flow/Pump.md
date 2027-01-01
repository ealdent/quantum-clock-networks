# The exact price of a visible start

[Study 26](README.md) · [Keep the same interacting law](Reader.md) · [One lasting bit](Latch.md) · [Stationary alternatives](Archive.md) · [Lean identity](formal/LatchPump.lean)

Can approximate stationarity rescue the independent-clock explanation? For an exact permanent write the answer has a sharp numerical boundary, even with arbitrarily many hidden degrees of freedom.

Let $U$ be one step on the **whole material system including the recording device**. A normalized seed $\psi$ gives the exact [blank then written](Latch.md) result. Let $V$ be any independent clock step and $\rho$ any normal joint state. A clock-only effect supplies the seed with probability $q>0$. Denote $A=U\otimes V$, using material-first order. Then
$$
\boxed{\quad D(\rho,A\rho A^*)\ge q,\qquad
F_{\rm root}(\rho,A\rho A^*)\le\sqrt{1-q^2}.\quad} \tag{1}
$$
Here $D$ is half trace norm and $F_{\rm root}$ is the maximum absolute overlap of purifications. Both bounds are simultaneously attainable for every $q$. This is a one-step stationarity defect. A small *conditional* effect with an arbitrarily rare successful start is consistent with a small defect.

## The translating cut

By [the bit theorem](Latch.md) the vectors $\psi_j=U^j\psi$ are orthonormal for all integer $j$. Put $P_j=|\psi_j\rangle\langle\psi_j|\otimes I$ and let $Q=\sum_{j\ge1}P_j$. These are global tests used in the proof. No local reader is promised access to them. There is an exact operator identity
$$
A^* Q A=Q+P_0.
$$
If $p=\mathrm{Tr}(\rho P_0)$ then $p\ge q$ since the unread material state dominates $q|\psi\rangle\langle\psi|$. The probability of $Q$ changes by $p$ in one free step. This proves the first inequality. It also works for a mixed seed by replacing its ray by its support if that entire support passes the exact bit test. A finite periodic imitator must include a return through the other end of the cut.

For a pure state $\Psi$, align the phase of $A$ so that $f=\langle\Psi,A\Psi\rangle\ge0$. For $0<q\le1$ put $r=\sqrt{(1-q)/(1+q)}$. Orthogonality of the two sides and the preceding operator identity give
$$
\begin{aligned}
&\|Q(\Psi-r A\Psi)\|^2+
 \|(I-Q)(A\Psi-r\Psi)\|^2 +(1-r^2)(p-q)\\
&\hspace{25mm}=2r\big(\sqrt{1-q^2}-f\big). \tag{2}
\end{aligned}
$$
At $q=1$ the two states are orthogonal since the probability of $Q$ changes by one. In general $p^2+f^2\le1$, also by minimizing the sum of the two squares as a quadratic in an arbitrary real parameter. Apply this to any purifications, extending the cut by identity on auxiliary factors. The probability difference is still $p$. This proves (1) for mixed states. [LatchPump](formal/LatchPump.lean) proves the disk bound, deficit and equality conditions from the two orthogonal splittings. The projection identity and use of purifications here are written.

## Rigidity and near equality for pure states

Absorb the aligned phase into $V$. Define $b=P_0\Psi$. For fixed $b$ the vector
$$
G_r(b)=\sum_{j\in\mathbb Z} r^{|j|} A^j b
$$
has $P_0G_r(b)=b$ and both squared residuals in (2) zero. This follows term by term from the definition of $Q$. If $z=\Psi-G_r(b)$, then $P_0 z=0$. Both $(Qz,(I-Q)Az)$ and $(QAz,(I-Q)z)$ have norm $\|z\|$ by the same cut identity. The reverse triangle inequality for their difference with weights $1,-r$ proves
$$
(1-r)^2\|\Psi-G_r(b)\|^2+(1-r^2)(p-q)
\le 2r(\sqrt{1-q^2}-f).
$$
Thus equality in the pure-state overlap bound forces $p=q$ and a unique two-sided geometric envelope around the start, with no additional component outside the occupied orbit. The estimate weakens when $q$ is tiny.

Write $b=\sqrt q\,\psi\otimes c$ at equality. For $0<q<1$ the effect $B$ preparing $\psi$ has $\langle c,Bc\rangle=1$ and $\langle V^j c,BV^j c\rangle=0$ for every $j\ne0$, by expanding the conditional material diagonal. Thus $Bc=c$ and $BV^j c=0$. This forces **all clock translates of $c$ to be mutually orthogonal**. The two independent clocks are a conclusion of saturation, starting from just a binary register on the material side. The exception at $q=1$ has a single occupied date.

Conversely, supply a bilateral clock basis $c_j=V^j c$ and take
$$
\Psi=\sqrt q\,\sum_{j\in\mathbb Z}r^{|j|}\psi_j\otimes c_j .
$$
The norm is one because $q(1+r^2)/(1-r^2)=1$. The clock projector onto $c$ prepares the seed with probability $q$. Adjacent overlap is $2qr/(1-r^2)=\sqrt{1-q^2}$. For pure states the trace distance is $\sqrt{1-f^2}$. Thus even unlimited ancillary space cannot improve (1).

For **mixed states** trace-distance equality alone cannot give this rigidity. A uniform classical mixture of $N$ consecutive correlated date pairs $(\psi_j,c_j)$ has $q=1/N$ and $D=1/N$ because one endpoint leaves the support and another enters. Its root fidelity is $1-1/N$, below the upper bound for $N>1$.

## The energy or interaction a reference would have to supply

For a pure prepared state let $A=e^{-iKT/\hbar}$ be the independent step with self-adjoint additive generator $K$. With $\sigma=\Delta_\Psi K$, the path of rays has speed $\sigma/\hbar$. One short derivation removes the mean phase. Differentiating its real overlap $b(t)$ with the starting vector gives $|b'|\le(\sigma/\hbar)\sqrt{1-b^2}$ by orthogonal projection on the real unit sphere. Apply the arccosine first to $(1-\eta)b$ and take $\eta\downarrow0$. The ray angle is at most this real angle. Hence
$$
\sigma T/\hbar\ge\arcsin q .
$$
If the actual total law has a bounded extra interaction $J$ and $(K+J)\Psi=E\Psi$, then $\sigma=\|(I-|\Psi\rangle\langle\Psi|)J\Psi\|\le\|J\|$. The same lower bound holds for $\|J\|T/\hbar$. These bounds charge the total interaction allowed to leave the independent motion. A genuinely interacting model need not be close to either independent subsystem orbit for long.

**Sharp small-probability coefficient.** Take $T=\hbar=1$. Center the uniform first band of the material clock at zero, $u\in[-\pi,\pi]$, with seed constant $1/\sqrt{2\pi}$ for Lebesgue measure. The extra clock uses $v\in[-\pi-w,\pi+w]$. Shift both spectra back by constants if nonnegative energies are desired. Choose $a\downarrow0$, $w=\sqrt a$ and
$$
g_a(z)=\frac{C_a\,\mathbf1_{|z|\le w}}{a^2+z^2},\qquad
\Psi(u,v)=g_a(u+v)/\sqrt{2\pi}
$$
with $g_a$ normalized and positive on its support. The integration limits contain the full support for every $u$. The constant normalized clock vector prepares the exact seed with
$$
q=\frac{(\int g_a)^2}{2\pi+2w}\sim a,\qquad
\sigma^2=\int z^2 |g_a(z)|^2dz\sim a^2.
$$
Indeed after $z=ay$ the full-line integrals of $(1+y^2)^{-1}$, $(1+y^2)^{-2}$ and $y^2(1+y^2)^{-2}$ are $\pi,\pi/2,\pi/2$. To keep this joint vector exactly stationary add
$J=-|\chi\rangle\langle\Psi|-|\Psi\rangle\langle\chi|$ with $\chi=(K-\langle K\rangle)\Psi$. It has norm $\sigma$ and cancels the residual. Thus the lower bound has the sharp leading coefficient for rare preparations with arbitrary interactions. This example permits a nonlocal rank-two coupling. No equality claim for the variance bound at every fixed $q$ follows from one-step saturation.

## What this does and does not settle

The test rules out an **independent**, normal, stationary clock comparison which purports to prepare an operational start for a fixed material law at positive probability. It explicitly exhibits an interacting stationary alternative if only that preparation is asked for. After preparation, continuing with the interaction present may spoil the promised write. A stronger test must enforce the writer, clock access and subsequent readout within the same physical law. Conditional steering is not itself an independently implemented start.
