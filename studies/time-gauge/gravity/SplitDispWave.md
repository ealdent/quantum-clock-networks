# Axial harmonics of the finite normal

Import `SplitDispWave` and open `ADM.Split.Dispersion`. For side length $N=n+1$, mesh $h=2\pi/N$, integer $k$ and phases $\delta,\varepsilon$, set $u=a\cos(kx_0+\delta)$ and $v=b\cos(kx_0+\varepsilon)$ on the actual periodic nodes. Sine uses a phase offset $-\pi/2$. The exact inner product in `mean_pair` includes both possible congruences $k\equiv\pm l\pmod N$. The single-mode normalization $1/2$ holds when $N\nmid 2k$, precisely `Nonalias n k`.

Under that condition, `old_phases` and `new_phases` give the degree-two coefficient $(b^2+\omega^2 a^2)/4$. Both symbols take the form
$$\omega^2=4\sigma^2-3\frac{\sin(kh)}{h}\frac{\sin(2kh)}{2h}.$$
The original stencil has $\sigma=\sin(kh)/h$. For the nearest-neighbor second difference, $\sigma=2\sin(kh/2)/h$. The latter theorem requires a replacement expression satisfying `SecondAlong` for the explicit `lap` operator. Equal-phase wrappers are `old_mode` and `new_mode`. These finite classical coefficients alone do not establish dynamical stability of a quantized theory.

Replay order is `SplitDispWaveBase`, `SplitDispWaveShift`, `SplitDispWaveAlias`, `SplitDispWaveOrthogonal`, `SplitDispWave`.
