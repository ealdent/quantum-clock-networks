# Equivariant spacelike surfaces on the torus

Use `ADM.Slice.LocalAction.Torus`. Import `SliceAdmissibleTorus` for the general results and `SliceAdmissibleTorusEinstein` for the chart application. The first two dependencies in the suite are `SliceAdmissibleTorusBase` and `SliceAdmissibleTorusMargin`.

For deck translations \(\delta_i\in V\), the class `U F δ` consists of all smooth surfaces satisfying
\[
 A(x+2\pi e_i)=A(x)+\delta_i,
 \qquad jA(x)\in\bigcap_\xi\operatorname{dom}(F_\xi)
 \quad\text{for every }x.
\]
The hypothesis `Periodic F δ` requires the common patch to be invariant under the corresponding jet translations and each normal to agree before and after the translation on the patch. `Equivariant.jet_shift` proves the tangent map itself is periodic. `mem_of_change` transfers membership to any other smooth globally admissible surface whose difference from the original one is periodic.

* `margin H hper ha` derives a uniform positive first-jet margin for every member from openness. Compactness applies to the spatial box, then `of_box` reduces every point on the cover to that box by integer multiples of its periods. Position may be unbounded on the cover.
* `line_stays` proves that every smooth periodic perturbation gives a short two-sided admissible line. Its first jet is bounded on the box and hence globally. `deform_stays` applies this to simultaneous smooth periodic lapse and shift. `stays H hper ha hp hP` gives precisely `Stays (U F δ) F A P`, with a time neighborhood allowed to depend on the frame label. `margin_of_open` and `stays_of_open` need only an open common patch in place of a smooth family.
* `pulse l` gives a smooth periodic lapse vanishing at zero with derivative \(l\). `approach` realizes the two independent limiting tangent maps by separated sites on surfaces in this same class, using the ripple construction.

The deck choice `spatial i = (0,2π • TorusSpace.axis i)` preserves the time coordinate. `spatial_of_metric` transfers the periodic ambient metric and event domain through the complete Lorentzian projection and normalization. `frame_spatial` and `segment_spatial` apply to the actual atlas metric including lapse and shift, without spatial homogeneity. `periodic_of_spatial` assembles any family of such frames. For the compact vacuum shape family `EinsteinBand.frames w b`, `band_periodic`, `band_horizontal`, `band_margin` and `band_stays` give the requested application for every \(|t|<a\).

These are statements about globally admissible immersion jets and deformation lines. They do not assert global injectivity or supply a representation of the constraints.
