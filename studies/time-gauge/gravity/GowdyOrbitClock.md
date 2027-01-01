# Reading orbit area from the gravitational wave

**Question.** The [metric](SplitAreal.md) gives a positive clock reading $R=T/s$ and the [state](GowdyOrbitRead.md) remembers a wave shape. Can the wave tell us $R$ if the observer is not told the final slice?

**Local answer.** Yes in this reduced model. For every nonconstant longitudinal polarized profile there is a nonzero harmonic. Fix the launch time $s$ and any positive central time, including $s$ itself. There is a closed interval containing that center in its interior where one can estimate both the final area and the original strength of that harmonic. The apparatus needs a choice of harmonic, positive lower and finite upper bounds on its strength, the time window and the controlled preparation amplitude $r\ge 1$. It needs no spatial phase or exact strength. No reference harmonic has to be added.

[SplitArealRead.local_clock](SplitArealRead.lean) combines the metric, profile and quantum probability statements. Its illustrative bounds are half and twice the true strength. [LocalRead.clock](GowdyLocalRead.lean) works with **any** such bounds, with the same device for the entire class. [SplitArealReadMode.occupied](SplitArealReadMode.lean) proves existence by contradiction. If every nonzero harmonic vanished, every translation would leave the profile unchanged. Nothing in this proof finds a particular harmonic or its bounds from a single unknown specimen.

## How one state gives a finite record

Let $X_i,Y_i$ be the two initial momentum labels of the full packet before multiplication by $r$, and $\rho=\sqrt{X_i^2+Y_i^2}>0$ at the selected site. The device uses the three settings $(1,0),(0,1),(1,1)$ and dials of strength $c/r$. Each trial records a random setting and one bit. The [three squared responses](GowdyLocalSite.lean) determine the evolved momentum column times $\rho$ up to an overall sign. The transfer matrix is invertible and the [angle of the column](GowdyLocalSiteAngle.lean) changes strictly on a sufficiently short interval. The angle fixes the final time there, and the length then fixes $\rho$. Compactness permits one calibration $c$ and a single [decoder](GowdyLocalCode.lean) for the rectangle.

The probability calculation uses the norm limit of the projected packet, including all unmeasured harmonics. With any common upper bound on $\sum_i (i+1)^2(X_i^2+Y_i^2)$, the [residual](GowdyLocalQuantum.lean) controls the squared deviation of the branches on that state. For any fixed tolerance $\delta>0$, the [bound](GowdyLocalReadRisk.lean) is

$$
\Pr\left[\max\{|\widehat{\rho}-\rho|,|\widehat R-R|\}\ge\delta\right]
\ \le\ U_\delta/n+V_\delta n/r
\ \le\ C_\delta/\sqrt r
\qquad(n=\lfloor\sqrt r\rfloor).
$$

The first term comes from ideal sampling. The second controls disturbance during successive operations on **one** input. The ideal independent law is an estimate used in the proof. The actual branches compose on the original state. This is a bound on the chance of missing a *fixed* tolerance. There is no stated uniform scaling of root mean square error as the tolerance shrinks.

## Wider windows and the cost of references

For a prescribed compact set of ordered positive endpoint pairs, the [finite design](GowdySingleFinite.lean) may require more harmonics. The ratio $T/s$ is continuous and has the same value 1 on every diagonal pair. [OrbitClock](GowdyOrbitClock.lean) extends that design to the full translation-averaged state. Here the apparatus is calibrated to the selected initial radii. The scale $s$ used to turn the launch profile into labels is held fixed across this family of preparations.

* With every selected site occupied, choose a common lower bound $1/w$ for the radii, $w\ge1$. At amplitude $r=Aw^2$ the failure probability is at most $C_\delta/\sqrt A$.
* For missing sites, insert $(1/(b\sqrt A),0)$ only at the selected empty sites, with fixed $b\ge1$ sufficiently large. Now $r=b^2 A^2$. The [weighted squared change](GowdyOrbitClockSignal.lean) **before** amplification is at most $\sum_{i\text{ inserted}}(i+1)^2/(b^2 A)$. After amplification each inserted reference grows like $b A^{3/2}$. This costs real preparation resources and can fix a spatial phase relative to the old profile. No small change in Hilbert norm or preservation of equivalent translated inputs is claimed. [Distinct original orbits](GowdyOrbitClockRetain.lean) remain asymptotically distinguishable for a common choice of $b$ and selected sites.

For both experiments the [history construction](GowdyOrbitClockHistory.lean) lifts every finite event, commutes with the history constraint flow, descends to the physical quotient and gives the same Born mass at the specified reading. This is an inference about a conditional experiment. It still assumes the reduced dynamics, a specified preparation and access to the measurement at the unknown slice. It supplies no mechanism for triggering that measurement. The large amplitude family is a sequence of different preparations. Increasing it for a fixed profile is not yet a proof of a semiclassical limit of the same four-geometry.
