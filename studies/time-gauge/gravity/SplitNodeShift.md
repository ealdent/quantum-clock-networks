# Spatial shifts from nodal data

Import `SplitNodeShift` and open `ADM.Split.NodeShift`. The definitions alone are in `SplitNodeShiftBase`.

In `spatial X` each derivative of a shift component is a centered radius-one grid difference of its values. The metric factors `moved` and `movedD` keep the existing displacement. The coefficient difference contributes only empty field words, so the argument separating the momentum and metric letters still applies (`fit_spatial`). The three pair brackets are exact Wick quantizations of their respective grid Poisson brackets at every cutoff via `W.Safe.eqn`.

On smooth continuum data the coefficient differences give the original derivatives. The resulting density is the momentum paired with the Lie derivative of the metric (`val_spatial`). Both the continuum functional and its limiting form agree with the original shift (`continuum`, `spatial_form`).

`brackets` proves all three divided commutator limits using the nodal shift `DS` and the nearest-neighbor normal `Laplace.CE`. `brackets_centered` does the same for the original normal `SplitADM.C`. The targets remain the original metric-dependent shift, the normal with the lapse rate, and the shift with the Lie bracket of vector fields.

`bracket_response` also compares the first prescription to separately discretized outputs after any fixed list of linear commutators. The normal and ordinary shift outputs use `CE` and `DS`. The metric-dependent output retains `SplitADM.B`, including its original lapse derivatives.

These are limits of matrix elements between fixed polynomial states. They do not imply equality of the finite-grid commutators to separately discretized outputs, strong operator convergence, or closure under general nonlinear insertions.
