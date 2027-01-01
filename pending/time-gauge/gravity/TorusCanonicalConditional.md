# Conditioning a second signal on the measured clock

Import `TorusCanonicalConditional` and open `ADM.Quantum.Osgood.Quadratic.Canonical.Quotient`. A finite physical POVM at each (h>0) returns one outcome (i). Both the clock display (d_h(i)) and a flag `keep h i` are functions of that same outcome. Outcomes with identical clock values can have different flags. The experiment uses a normalized launch (v_h) and the actual `clockU` evolution, with the same operators at every scale.

For a fixed sampling law `μ`, `selected` is the quotient Born expectation of the sum of time-averaged effects over a finite subset of outcomes. `selected_record` and `selected_joint` identify it with an event of the joint history POVM that retains the full outcome index and discards the true scale. `selected_integral` gives the integrated conditional Born formula. `flag_given` takes the ratio for the filtered subsets “display in B and flag” and “display in B”. Neither subset uses a measurement of the true scale.

The two assumptions concern separate marginals at each scale. `Calibrated` controls clock error. `TracksFlag` controls the difference between the unconditional flag probability and a target (g(t)), uniformly over the calibration window. It already implies continuity of (g) there by `flag_continuous`. Dependence of the two pieces of the outcome is unrestricted. In particular, `selected_error` bounds the error incurred by replacing true-bin selection with displayed-bin selection by the probability of disagreement about bin membership.

For any fixed probability prior supported on the window and any measurable B of positive mass with null boundary, `selected_nonrare` puts the denominator above half the prior mass eventually. `flag_prior` gives the limit

    P(flag | display in B) → (∫_B g(t) dμ(t)) / μ(B).

For the uniform log-scale prior, apply `flag_interval β ρ w he hv hc hk hl hr hlr` with the POVM and unit hypotheses, the two marginal assumptions, and `-a ≤ l`, `r ≤ a`, `l < r`. The answer is the ordinary interval average. `flag_shrinking` then recovers (g(x)) at each interior point by first taking (h↓0) for a fixed symmetric bin and then shrinking its radius. Arbitrarily fast joint shrinking of rare bins is outside this guarantee. The scale sampling law is supplied separately from group averaging. The result requires neither a second copy nor independent outcomes and does not assert conditioning on a probability-zero event.
