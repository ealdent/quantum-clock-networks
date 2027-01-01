# Reversal of the clipped energy symbol

Import `TorusReversalChart` for `ADM.Quantum.Reversal.symbol_reverse`.

1. `TorusReversalChartClassical` proves that reversing the free momenta and changing branch from `c` to `-c` preserves the normalized metric, negates the solved momentum and preserves the reduced Hamiltonian. The proof uses the projected constraints and `Complementary.chart_unique` on the common chart domain, so it needs no condition on translation charge.
2. `TorusReversalChart` uses `tau` from `TorusReversalBase`. The sign swap together with conjugation sends the sum to its conjugate and the difference to minus its conjugate. This fixes every raw position and reverses every raw momentum, including the homogeneous modes. Odd radial clipping carries the identity to arbitrary labels and real amplitudes, including saturated inputs.

For a common radius and the same frame and width, `symbol_reverse b ρ hu hv m r hr z` gives `symbol b ρ hv m r (tau z) = symbol b ρ hu m r z`. With `TorusClipTime` imported, use `time s a r` and `time_mem hu.pos s r` for any clamped time.
