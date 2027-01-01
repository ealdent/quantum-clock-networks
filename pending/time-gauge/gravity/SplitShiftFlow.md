# The nodal shift at a flat metric

Import `SplitShiftFlow` and open `ADM.Split.ShiftFlow`. All formulas hold on every finite periodic grid. The smooth vector fields X and Y may have all three components and arbitrary spatial dependence. The raw momentum can be arbitrary.

Write B(X) for `strain n X`, the sum of the sampled centered derivatives Dᵢ Xⱼ and Dⱼ Xᵢ. The data `vary z X` replace the raw metric by B(X) and retain the original momenta. B(X) is a variation and need not define a positive metric.

At the identity metric, `directed_grid` shows that any offset gives the mean of the raw momentum contracted with B(X). Symmetry removes the momentum projection from this contraction. By `flat_grid` the affine blend gives the same value as the original nodal shift. By `momentum` its momentum derivative multiplied by the site count is B(X).

For any initial metric, `directed_line` and `blend_line` prove exact linearity in all metric entries at fixed momentum. Thus the change of the X generator along B(Y) is its value at `vary z Y`.

With G(r,X) the grid expression for `EvenNode.blend r X`, `bracket hz r s X Y` proves

```
{G(r,X), G(s,Y)}(z) = G(r,X)(vary z Y) - G(s,Y)(vary z X).
```

Only the starting metric z must be flat. The real weights r and s are independent. The formula retains each offset on the right, so equality of shift values at the starting metric alone does not imply equality of their Poisson brackets.
