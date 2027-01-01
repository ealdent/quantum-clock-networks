# Longitudinal nodal shift

Import `SplitAxialLie`. In `ADM.Split.AxialLie`, `long u` is the shift with component u along axis zero and all other components zero. Only the sampled function `U = sample n u` must be axial. Write `D = gridDiff n 0 r1` and `m = Three.BetaTest.movedSite`.

`Shape.spatial` proves that on the diagonal metric with entries h, 1, 1 the exact nodal integrand is

```
momentumAt z x 0 0 * (U x * D h (m x) + 2 * D U x * h (m x)).
```

The shift and its derivative are evaluated at the original site. Both metric terms use the displaced site. There is no axial assumption on the metric profile or the momentum.

At the identity metric, `momentum` gives the canonical momentum derivative multiplied by the site count. It equals twice the centered difference of U in slot (0,0), and zero elsewhere. `metric` gives the directional derivative for an arbitrary change to the (0,0) metric entry. Its value is the grid mean of the displayed formula with h equal to the direction. `momentum_line` and `metric_line` prove the exact affine formulas for every real variation parameter and every grid size.
