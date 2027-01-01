# A clock that reads the three-wave term

Import `TorusWaveRead`, namespace `ADM.Quantum.TorusAtlas.Clip.WaveRead`. The main result is `three_wave_clock`. The construction uses two interior vacuum data and exactly neutral quantum superpositions. A binary survival test distinguishes their Einstein evolution from the class of pairwise launch energies below. Two detector settings also give a calibrated reading of log scale.

## Why two physical inputs suffice

Start with the [eight corners](TorusInsideWave.md) on a fixed closed 3–4–5 triangle of polarized wave sites \(i,j,k\), with \(k_i+k_j=k_k\). Vary the signs of the two cosine momenta and the third cosine position. All amplitudes are \(d\) in normalized coordinates, hence already include the spatial envelope when converted to physical modes. The whole box solves the exact vacuum constraints. All homogeneous shear coordinates vanish.

Translating along one incoming axis by half a wavelength flips that wave and the outgoing wave. The corresponding translation along the other incoming axis flips the other pair. `first_turn`, `second_turn` and `turn_label` verify these statements on circular oscillator labels. Thus every invariant function on the eight corners takes at most two values, determined by the product of the three signs. Let \(K\) be the energy on \((+,+,+)\), and \(L\) on \((+,+,-)\). The names `high` and `low` refer to the sign of the last coordinate. The sign of the energy difference is unrestricted.

`splitting` and `distinct_energies` prove for every sufficiently small \(d>0\)
\[
 4(K-L)=\Delta(d)=\sum_{x,y,z=\pm1}xyz\,H_d(x,y,z)\ne0 .
\]
Both classes really occur, since an invariant distinguishes them. By `pairwise_equal`, any invariant energy admitting a decomposition \(g(x,y)+l(x,z)+n(y,z)\) has \(K=L\). This includes arbitrary one-sign terms and constants. Higher interactions can contribute to the same contrast at finite amplitude. The cubic coefficient is isolated by taking \(d\downarrow0\).

## How the measurement works

Let \(s\) be the launch log scale, \(h=\hbar>0\), \(\kappa=-4/c\), \(\nu_d=\kappa(K-L)\). Take arbitrary positive fixed frame widths. At each \(h\) form the two [finite neutral packets](TorusCappedPacket.md) centered at the minus and plus corners. Distinct approximate eigenvalues of the same self-adjoint launch operator force their overlap to tend to zero (`almost_orthogonal`). Subtract the projection of the second onto the first and normalize. This changes the vector by a norm tending to zero, preserving localization (`correction`). The resulting arms \(p_h,q_h\) are exactly orthonormal.

For small \(h\) both arms and every detector below have **no vacuum coefficient and no shear excitations**. Only the six circular slots of the three sites are used. The hard occupation bound is \(h|\mu|\le d^2 C\) for any \(C\) above the larger squared norm of the two unit-amplitude labels (`quadratic_price`, `prepare`, `Arms.detectors`). The unit-amplitude labels here only set the cost. We never evaluate a Hamiltonian on unit-amplitude data outside its chart.

Prepare \(X_h=(p_h+q_h)/\sqrt2\). After a log-scale displacement \(hv\), measure the rank-one projector of \(X_h\), or on another copy that of \(Y_h=(p_h+i q_h)/\sqrt2\). `Arms.rotation` proves the Hilbert-norm estimate
\[
 U_h(s,s+hv)X_h =
 \frac{e^{-i\kappa Lv}}{\sqrt2}\left(p_h+e^{-i\nu_d v}q_h\right)+o(1)
\]
uniformly on any fixed \(0\le v\le D\). The evolution here is the full countable [clipped unitary](TorusClip.md). The prepared subspace need not be invariant. The norm estimate controls probabilities for arbitrary unit rank-one detectors.


The two yes-probabilities converge to
\[
   \big((1+\cos(\nu_d v))/2,\ (1-\sin(\nu_d v))/2\big).
\]
`Dial.current` gives the slope of the second setting, \(P_Y'(v)\to-\nu_d/2\) as \((h,v)\to(0^+,0)\). On \(0\le v\le\pi/|\nu_d|\), `Dial.resolves` proves a finite-\(h\) lower Lipschitz bound \(|\nu_d|/(4\pi)\) for the actual pair in the maximum norm. `timing` gives the [finite-shot bound](TorusShort.md) with this frequency, using only the limiting calibration. `uniform` gives a common small-\(h\) threshold at fixed amplitude and widths for any specified accuracy in the pair, the binary endpoint and exact separation. This includes all spatial cutoffs retaining the three sites, the continuum and the five [exterior alternatives](TorusChoice.md).

## Two discrimination tests

1. Use \(v=\pi/|\nu_d|\). In the Einstein dynamics the survival probability tends to zero. In every fixed `Alternative` it tends to one (`distinguish`). The latter asks for equicontinuity at launch of the unscaled generators and local packet center values from a symmetric pairwise energy. `of_symbol` verifies the center hypotheses for any fixed continuous bounded invariant anti-Wick launch symbol with this pairwise restriction. `frozen_alternative` constructs the time-independent case.
2. Use only the signed cubic coefficient
\[
 \gamma=\frac{\kappa}{4}\lim_{d\downarrow0}\Delta(d)/d^3
        =2\kappa D^3 H_w[(p_i),(p_j),(q_k)]\ne0 .
\]
Here \(H_w\) is the weak-chart Hamiltonian evaluated at the origin at scale \(s\), with the three directions weakened as in [the corner formula](TorusInsideWave.md). `coefficient` proves \(\nu_d/d^3\to\gamma\). `calibration` gives the limiting pair with angle \(\gamma w\) for displacement \(hw/d^3\), uniformly on compact nonnegative \(w\)-intervals. `leading_test` sets \(w=\pi/|\gamma|\). For any requested error \(\epsilon>0\), choose any sufficiently small positive \(d\), then the frame, a cap with slack, the preparations and any fixed alternative. For all sufficiently small \(h\), the Einstein probability is at most \(\epsilon\) and the alternative probability exceeds \(1-\epsilon\), with the same device. Report the alternative on survival and the Einstein model otherwise. Each conditional error is at most \(\epsilon\).

The order of choices matters. The smallness threshold for \(h\) can depend on \(d\), the frame, the packet family and the competitor. The result gives no simultaneous rate for taking the amplitude and Planck constant to zero. This tests an interaction in this reduced quantum theory. A classical nonlinear wave model could also have a nonzero third mixed difference. These tests alone do not resolve that distinction, determine the correct continuation or establish a physical laboratory implementation.
