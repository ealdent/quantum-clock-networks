import SplitADM
import SplitADMStencil
import SplitProbe

/-! # Vacuum Lorentzian ADM commutators as forms on the common test space -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Filter TorusSpace
namespace W
open SplitWick.Wave.Cube (Frequency side scale frame)
variable {κ : Type} [DecidableEq κ] [Fintype κ]

open SplitADM

theorem cc (f g : R) : Safe (.fork (C f) (C g)) :=
  ⟨trivial,trivial,fun j =>
    Normal.hh (F:=system (index j) Slot) (t:=Wave.Cube.siteScale (index j+1))
      rfl (fit_normal (index_ge j)) f g⟩

theorem dc (X : Vec R) (f : R) : Safe (.fork (D X) (C f)) :=
  ⟨trivial,trivial,fun j =>
    Shift.dh (F:=system (index j) Slot) (t:=Wave.Cube.siteScale (index j+1))
      rfl (fit_shift _ X) (index_ge j) (fit_normal (index_ge j)) f⟩

theorem dd (X Y : Vec R) : Safe (.fork (D X) (D Y)) :=
  ⟨trivial,trivial,fun j =>
    Shift.dd (F:=system (index j) Slot) (t:=Wave.Cube.siteScale (index j+1))
      rfl (fit_shift _ X) (fit_shift _ Y)⟩

/-- On a single sequence of finite grids, for every pair of fixed polynomial
states, the three divided operator commutators converge to the forms of the
three respective ADM generators. The first target contains the metric. -/
theorem brackets (X Y : Vec R) (f g : R) :
    Wave.Converges (fun j => quantum j (.fork (C f) (C g))) (form (betaShift f g)) ∧
    Wave.Converges (fun j => quantum j (.fork (D X) (C f))) (form (normal (lapseRate X f))) ∧
    Wave.Converges (fun j => quantum j (.fork (D X) (D Y))) (form (SplitADM.shift (chart.br X Y))) :=
  ⟨(cc f g).limit (CC f g), (dc X f).limit (DC X f), (dd X Y).limit (DD X Y)⟩

/-- Independent discretization of the metric-dependent shift agrees after
arbitrary fixed linear tests. In particular the empty list tests the pair. -/
theorem metric_response (f g : R) (es : List E) (he : ∀ e ∈ es, degree e ≤ 1)
    (u v : Grid.Poly Frequency Slot) :
    Tendsto (fun j => Grid.gram u (quantum j (probe (.fork (C f) (C g)) es) v) -
      Grid.gram u (quantum j (probe (B f g) es) v)) atTop (𝓝 0) :=
  response (cc f g) (show Safe (B f g) from trivial) (CC f g) es he u v

end W

#print axioms W.cc
#print axioms W.dc
#print axioms W.dd
#print axioms W.brackets
#print axioms W.metric_response

end ADM.Split
