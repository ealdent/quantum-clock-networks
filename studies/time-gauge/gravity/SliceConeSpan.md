# A uniform two-event cone on the spatial torus

The declarations are in `ADM.Slice.LocalAction.Torus`. The earlier `SliceConeStep` already constructs a smooth periodic graph through two prescribed events with horizontal derivatives. Here the phase of its sine coordinate is chosen at the midpoint of the two lifts in a separating direction. The coordinate gap is then twice the half-chord
\[
 d(x,y)=\max_{i=1,2,3}|\sin((x_i-y_i)/2)|
\]
in that direction. This choice works even across a period boundary and at arbitrarily short separation.

`chord_pos_iff` identifies positive distance with `SlopeSeparated`. `chord_zero_iff` identifies zero distance with equality modulo the deck lattice. `chord_add_left`, `chord_add_right` and `chord_triangle` give translation invariance and the triangle inequality. Jordan's inequality gives `chord_lower`, namely \(d(x,y)\ge |x_i-y_i|/\pi\) for \(|x_i-y_i|\le\pi\).

Suppose every perturbation of the horizontal first jet at time b by norm less than r lies in the common patch at every spatial point. `EU.cone_radius` proves that
\[
 |u-b|<r/2,\qquad |t-u|<\frac{r}{\pi+2}\,d(x,y)
\]
suffice for a single admissible embedded graph with exactly the horizontal jets at \((u,x)\) and \((t,y)\). The height change from u and the operator norm of its derivative are both below \(r/2\) by the existing cosine interpolation bound. The spatial projection is the identity, giving a global lower distance bound with constant one.

`EU.cone_near` obtains a uniform positive constant from periodicity and openness of the common patch. `EU.cone` takes b and u equal to zero. `EU.band_cone` applies the result in the vacuum shape family. The strictly positive cone condition gives separation via `chord_forces`, so `EU.reach` then permits independent nearby jets for this pair. No uniform radius for these additional perturbations is asserted.

`grid n` uses the index type `Fin 3 → Fin n`, with \(n^3\) elements. `grid_translate` gives separation at least \(1/(\pi n)\) after any common translation. `grid_injective` proves these are distinct sites on the quotient. `grid_unique_near` allows one arbitrary additional event with at most one grid site closer than half that separation. `EU.grid_cone` gives a common time-gap bound \(k/(\pi n)\) for all distinct ordered pairs. Each pair can have its own realizing surface.
