# Finite radiative energy windows

[SliceWeylLow.lean](SliceWeylLow.lean) imports [SliceWeylFock](SliceWeylFock.lean) and uses `ADM.Slice.Tidal.Fock.Low`. No neutrality hypothesis is needed.

`allowed B` consists of multisets without a zero-momentum constituent and with total frequency at most \(B\). Every constituent costs at least 1. Its **decoded** momentum lies in the integer cube \([-\lceil B\rceil_+,\lceil B\rceil_+]^3\) and its polarization has two choices. Removing one constituent lowers an integer budget by at least one. Induction on this budget proves `finite B`, including the vacuum at zero and the empty window below zero. Excluding the zero modes is essential.

`weight B x` sums the squared occupation coefficients over this finite window. For every \(x\) in the domain of `flow`, `energy_tail` gives
\[
 \max(B,0)\big(\|x\|^2-\mathrm{weight}(B,x)\big)
 \le \operatorname{Re}\langle x,Hx\rangle .
\]
Indeed the occupation coefficients of multisets containing a zero mode vanish in `Space`. Every remaining term outside the window has energy greater than \(B\). Summing uses [flow_energy_sum](SliceWeylFockFlow.lean). `energy_lower` specializes to unit vectors and \(B\ge0\).

For an arbitrary filter, pointwise decay of the radiative coefficient norms implies `weight_tendsto_zero` at each fixed budget. On eventually unit vectors in the generator domain, `energy_tendsto_atTop` then gives divergence of the mean energy. This implication requires decay of every fixed occupation, including the vacuum. The mechanism that forces such decay for a particular code is a separate question.
