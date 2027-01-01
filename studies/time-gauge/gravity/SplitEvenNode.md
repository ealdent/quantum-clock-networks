# Spatial shifts with both displacement signs

Import `SplitEvenNode` and open `ADM.Split.EvenNode`.
The leaf `DB r X` keeps the momentum at its site. It moves the metric and its
centered difference eight grid steps forward with weight `r` and eight steps
backward with weight `1-r`. Each term takes centered differences of the nodal
values of `X`. The choice `r = 1/2` averages the two displacements.

Every active word contains a momentum and a metric separated by seven to
nine steps along the first axis in one of the two directions. On grids
with `20 ≤ n`, no normal term supported within two steps of its center can
meet both of those sites. The theorem `exact_normal` therefore applies to
both normal stencils. The shift pair theorem `exact_shifts` uses only the
presence of one momentum and one metric, so it allows different weights
for each shift and applies on grids of every size.

For every fixed real weight, `brackets` gives all three limiting ADM form
identities with the edge normal and `brackets_centered` gives them with the
original normal. The two `bracket_response` theorems allow any fixed list
of linear insertions. The spatial output in `shift_response` can use a third
independent weight. No result here requires equality of the two displaced
generators at finite mesh.
