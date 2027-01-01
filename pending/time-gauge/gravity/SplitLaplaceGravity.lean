import SplitLaplaceFit
import SplitLaplaceContinuum

/-! # The corrected pure second derivative preserves the metric-dependent gravitational commutators -/
noncomputable section
namespace ADM.Split.Laplace
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair Dispersion
variable {n : ℕ}

open SplitWick.Wave.Cube (Frequency)
open W (quantum form index probe)

/-- The continuum right sides are independent of the replacement discretization. -/
theorem brackets (X Y : Vec R) (f g : R) :
    Wave.Converges (fun j => quantum j (.fork (CE f) (CE g))) (form (betaShift f g)) ∧
    Wave.Converges (fun j => quantum j (.fork (D X) (CE f))) (form (normal (lapseRate X f))) ∧
    Wave.Converges (fun j => quantum j (.fork (D X) (D Y))) (form (SplitADM.shift (chart.br X Y))) :=
  ⟨(cc f g).limit (continuum_CC f g),
    (dc X f).limit ((continuum_DC X f).trans (continuum _)),
    (W.dd X Y).limit (DD X Y)⟩

theorem metric_response (f g : R) (es : List E) (he : ∀ e ∈ es, Split.degree e ≤ 1)
    (u v : Grid.Poly Frequency Slot) :
    Tendsto (fun j => Grid.gram u (quantum j (probe (.fork (CE f) (CE g)) es) v) -
      Grid.gram u (quantum j (probe (B f g) es) v)) atTop (𝓝 0) :=
  W.response (cc f g) (show W.Safe (B f g) from trivial) (continuum_CC f g) es he u v

#print axioms brackets
#print axioms metric_response

end ADM.Split.Laplace
