# Spatial contact forces a quiet orbit without a meter derivative

Import `SliceQuiet` and open `ADM.Slice`. For a strongly continuous unitary group `hu : GroupLaw U` and a bounded self-adjoint meter with `ho : Orbit U Y Z`, write
\[
Z(t)=U(-t)YU(t),\qquad D(Y,V)=\|[Y,V]\|^2.
\]
`Orbit.cubic hu ho hA hf` proves that if \(A\subset\mathbb R\) has positive Lebesgue outer measure and \(Z(t)\) satisfies `SquareFits G g t (Z t)` for every \(t\in A\), then some finite \(C\ge0\) satisfies
\[
 D(Y,Z(d))\le C|d|^3
\]
on a whole neighborhood of zero. Thus \(\|[Y,Z(d)]\|/d\to0\) as \(d\downarrow0\), exactly `GroupLaw.Quiet U Y Y`. Use `Orbit.quiet_on` for a chosen subset, `Orbit.quiet` for the fit set itself, or `Orbit.quiet_countable` for a countable cover by choices of the event fields.

## What must be represented

At a selected time, `SquareFits` requires the box and graph hypotheses of `Fits` plus finite commutator comparison with local Bochner means of square-integrable operator densities. The weight for \(\int F\) is \(\int \|F\|^2\). The original basic comparison follows by Cauchy–Schwarz on the finite marked cell, as checked by `Controlled.square_basic` and `SquareFits.of_control`. The embedding frame, comparison costs and realizing densities may depend on the selected time. Each family uses common event fields and the same physical Hilbert space.

`SquareFits.mean`, `.bounded`, `.constant`, `.add`, `.mul` and `.ratio` supply direct constructions. The ratio requires \(Dy=N\) and a bounded left inverse of \(D\). At a fixed slice `Controlled.weak_limit` and `SquareFits.weak_limit` allow weak operator limits with a common comparison bound, by testing each limiting commutator against its output on a fixed input vector.

## Why an arbitrary positive outer measure set works

1. `GraphLaw.reverse` and `ContactSets.bound_sq` put the square-integrable density on the shrinking contact side. Applying `Controlled.cross` gives \(D(Z(t),Z(s))\le K(t)|s-t|^3L(s)\) with finite costs and just the ordinary spatial integral on the second side.
2. `SquareFits.controlled_part` uses countable subadditivity to bound both costs on one subset \(S\) of positive outer measure. Neither costs nor times have to be measurable.
3. `Orbit.defect_difference` identifies the left side exactly with \(D(Y,Z(s-t))\). The set of differences obeying the cubic estimate is closed by `Orbit.closed_defect`, since each separate vector test is continuous. It therefore contains \(\overline S-\overline S\). Applying Steinhaus to the measurable closed set \(\overline S\) gives the entire neighborhood. This step does not assert that \(S-S\) itself contains an interval.

The argument does not assume norm continuity of the meter, differentiability of its orbit, or invariance of a generator domain. It uses the spatial square-integrability comparison, the geometric contact hypotheses and an exact one-parameter group. The small commutator estimate alone is independent of any lower energy bound.
