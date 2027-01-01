# Algebraic action on represented sections

`SliceDescentBase` imports `SliceCommonNull`. In `ADM.Slice.Direct`,
a `Core f S` is a linear subspace of parameterized scalar tests for the
fixed frame and sites. Its members must be encoded and square integrable
at each surface. `C.sectionMap` forms the \(L^2\) class at each surface.
`C.space` is its range, and `C.rep` is the resulting linear surjection.
The lemma `C.rep_eq_iff` identifies represented equality with equality of
the full scalar tests outside one null set in the parameter.

`C.algebra` consists of fields of linear endomorphisms preserving the
core. This condition already puts the images back in the encoded,
square-integrable class. On the common conull set, applying such a field
to equal tests gives equal tests, so each field acts on `C.space`.

`SliceDescent` implements this action as the unital complex algebra map
`C.act`. A linear right inverse of `C.rep` supplies representatives for
the construction. `C.act_rep` proves the answer for every representative,
and `C.act_ae` gives the pointwise formula at each surface. Surjectivity
then makes the action unique. The construction is algebraic and makes
no assertion of boundedness, faithfulness or completeness of the range.
