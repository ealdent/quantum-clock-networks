# Growth of unrestricted stencil coefficients

Import `SplitSemiMass` and open `ADM.Split.Semi`. The exponent
`diffWeight e` tracks the number of differences multiplied in a term.
Sums take the maximum, products add the powers, and moves keep the power.

`mass_expand_bound` bounds each expanded density at every site by
`C * (n+1)^diffWeight e`. Every difference contributes at most one power
because its radius is a positive integer number of mesh steps. The sign
of the difference drops out under absolute values. This permits growing
step counts and arbitrary moves. Averaging over the grid cancels the
site count, giving `mass_grid_all` with the same exponent.

`mass_grid_bound` absorbs the constant with one extra power of j+1 along
`W.index j`. For finite component sets, `restrict_bound` bounds all
sampled field coordinates by j+1 eventually. The threshold can depend on
the smooth field or fixed expression.
