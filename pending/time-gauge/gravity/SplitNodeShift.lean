import SplitNodeShiftContinuum
import SplitNodeShiftFit
import SplitLaplaceGravity

/-! # ADM bracket limits with nodal spatial shifts and either normal stencil -/
noncomputable section
namespace ADM.Split.NodeShift
open SplitLimit TorusSpace SplitADM
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick Filter
open SplitWick.Wave.Cube (Frequency)
open Laplace (CE)
open W (quantum form probe target)

theorem spatial_form (X : Vec R) :
    form (spatial X) = form (SplitADM.shift X) := by
  have h : target (spatial X) = target (SplitADM.shift X) := continuum X
  have e := W.encodes (spatial X)
  rw [h] at e
  exact e.unique (W.encodes _)

/-- All three form limits use the original continuum right sides. -/
theorem brackets (X Y : Vec R) (f g : R) :
    Wave.Converges (fun j => quantum j (.fork (CE f) (CE g))) (form (betaShift f g)) ∧
    Wave.Converges (fun j => quantum j (.fork (DS X) (CE f))) (form (normal (lapseRate X f))) ∧
    Wave.Converges (fun j => quantum j (.fork (DS X) (DS Y))) (form (SplitADM.shift (chart.br X Y))) :=
  ⟨(Laplace.cc f g).limit (Laplace.continuum_CC f g),
    (dc X f).limit (continuum_DC X f), (dd X Y).limit (continuum_DD X Y)⟩

theorem brackets_centered (X Y : Vec R) (f g : R) :
    Wave.Converges (fun j => quantum j (.fork (C f) (C g))) (form (betaShift f g)) ∧
    Wave.Converges (fun j => quantum j (.fork (DS X) (C f))) (form (normal (lapseRate X f))) ∧
    Wave.Converges (fun j => quantum j (.fork (DS X) (DS Y))) (form (SplitADM.shift (chart.br X Y))) :=
  ⟨(W.cc f g).limit (CC f g), (dc_centered X f).limit (continuum_DC_centered X f),
    (dd X Y).limit (continuum_DD X Y)⟩

/-- The brackets and independently discretized outputs agree in matrix elements
after any fixed list of linear insertions. The scalar and vector outputs use
the same edge and nodal prescriptions as the inputs. -/
theorem bracket_response (X Y : Vec R) (f g : R) (es : List E)
    (he : ∀ e ∈ es, Split.degree e ≤ 1) (u v : Grid.Poly Frequency Slot) :
    Tendsto (fun j => Grid.gram u (quantum j (probe (.fork (CE f) (CE g)) es) v) -
      Grid.gram u (quantum j (probe (B f g) es) v)) atTop (𝓝 0) ∧
    Tendsto (fun j => Grid.gram u (quantum j (probe (.fork (DS X) (CE f)) es) v) -
      Grid.gram u (quantum j (probe (CE (lapseRate X f)) es) v)) atTop (𝓝 0) ∧
    Tendsto (fun j => Grid.gram u (quantum j (probe (.fork (DS X) (DS Y)) es) v) -
      Grid.gram u (quantum j (probe (DS (chart.br X Y)) es) v)) atTop (𝓝 0) :=
  ⟨Laplace.metric_response f g es he u v,
    W.response (dc X f) (show W.Safe (CE _) from trivial)
      ((continuum_DC X f).trans (Laplace.continuum _).symm) es he u v,
    W.response (dd X Y) (show W.Safe (DS _) from trivial)
      ((continuum_DD X Y).trans (continuum _).symm) es he u v⟩

#print axioms spatial_form
#print axioms brackets
#print axioms brackets_centered
#print axioms bracket_response

end ADM.Split.NodeShift
