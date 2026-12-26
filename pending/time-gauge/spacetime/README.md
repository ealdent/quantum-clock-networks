# Does spacetime follow from the pattern of interactions?

26 December 2026 · Research notes · Unreviewed, with Lean checks · In progress

The question is whether the pattern of interactions alone fixes the number of dimensions and the light-speed limit. Nothing about space, time, coordinates or light is put in. The input is a set of constraints with its commutators, and the subset of idle constraints, in which the two parts do not interact.

Proved so far:

- [Table](Table.lean) `forced`. If the idle constraints act on the differences of the readings as the moves that keep a quadratic form, then all other commutators are fixed up to one number.
- [Round](Round.lean) `round` and [Light](Light.lean) `lorentz`. If the differences have a notion of later that idle constraints respect, and there are as many idle constraints as pairs of differences, then "later" is a round light cone and the idle constraints are the rotations and boosts of relativity.
- [Arise](Arise.lean) `spacetime`. Together: with four or more independent interactions, an order, and as many idle constraints as an order allows, the constraints are the motions of a spacetime with one time, a finite speed that is the same in all directions, and one number left open, its curvature. `sole` shows that the constraints leave no choice of the light cone except which side is the future.
- [Model](Model.lean) `pattern`. The assumptions can be met for every curvature.
- [Small](Small.lean) `finite`. They cannot be met by finite Hermitian matrices, so a largest speed needs infinitely many states.
- [Four](Four.lean) `three`. If the differences of the readings are the observables of a quantum system with at least two levels, and later means positive, a light cone exists only for two levels, and then space has three dimensions.
- [Exchange](Exchange.lean) `exchange_comm`. Two parts with two levels each that exchange one excitation have this pattern, for every curvature.
