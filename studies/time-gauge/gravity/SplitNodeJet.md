# Prescribing first jets on periodic grids

`SplitNodeJet.lean` proves that the values and three first partial derivatives of
each component of a smooth periodic vector field can be chosen independently at
all the sites of any fixed grid. This includes the one-site grid. In
`ADM.Split.NodeJet.realize A D`, `A a s` specifies component `a` at site `s`,
and `D a i s` specifies its derivative in direction `i` there.

For any two distinct sites, some coordinate differs modulo the grid size.
The cosine of the corresponding angle difference therefore differs from one.
Subtracting one from the translated cosine and normalizing gives a function
equal to one at the chosen site and zero at the other.
Multiplying such factors over the other sites gives a cardinal function
`p`. The cubic `3p² − 2p³` preserves its sampled values and makes all
sampled first derivatives zero. This is `valueBasis`.

Multiplication by a translated sine gives `basis x i`. Its values vanish at
every site and its only nonzero sampled first derivative is one at site `x`
in direction `i`. The vector field `spike x a i` puts this function in
component `a`. The theorem `prescribe_zero` handles any collection of such
derivatives simultaneously.

The interpolants depend on the grid. These statements provide no uniform
derivative bounds as the mesh shrinks.
