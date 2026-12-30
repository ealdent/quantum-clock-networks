# A 24-site torus device

For each axis index `a`, use the positive unit vector along that axis
and the sum of the two other positive unit vectors. Include each vector
and its double. Their lengths give the four tones 1, 2, √2 and 2√2.
Each vector uses both polarizations. `sensor_injective`, `sensor_freq`
and `sites_card` verify the assignment and the count of 24 distinct sites.

The three axis indices select the initial pairs (1,0), (0,1) and (1,1).
Both polarizations start on the same line. The taps 1 and −i read the
real and imaginary parts of its evolved phase. The inverse of `sensor`
sets the initial phase on the selected sites. Elsewhere the choice of
line is arbitrary, and `initial_unit` still guarantees unit norm.

For parameters (k,x,t), `signature_cont` gives joint continuity where k ≠ 0.
Without any restriction on k, `signature_eq_iff` equates agreement of all
24 real readings with agreement of the three complex phases at each
of the four scaled frequencies. It makes no claim of parameter uniqueness.
