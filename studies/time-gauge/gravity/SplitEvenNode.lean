import SplitEvenNodeContinuum
import SplitEvenNodeSafe
import SplitLaplaceGravity

/-! Pair brackets and linear insertions for weighted nodal shifts and both normals. -/
noncomputable section
namespace ADM.Split.EvenNode
open SplitLimit TorusSpace SplitADM
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open SplitWick Filter
open SplitWick.Wave.Cube (Frequency)
open Laplace (CE)
open W (quantum form probe target)

theorem spatial_form (r : ℝ) (X : Vec R) :
    form (blend r X) = form (SplitADM.shift X) := by
  have h : target (blend r X) = target (SplitADM.shift X) := continuum r X
  have e := W.encodes (blend r X)
  rw [h] at e
  exact e.unique (W.encodes _)

theorem shift_bracket (r s : ℝ) (X Y : Vec R) :
    Wave.Converges (fun j => quantum j (.fork (DB r X) (DB s Y)))
      (form (SplitADM.shift (chart.br X Y))) :=
  (dd_mixed r s X Y).limit (continuum_DD_mixed r s X Y)

theorem brackets (r : ℝ) (X Y : Vec R) (f g : R) :
    Wave.Converges (fun j => quantum j (.fork (CE f) (CE g))) (form (betaShift f g)) ∧
    Wave.Converges (fun j => quantum j (.fork (DB r X) (CE f))) (form (normal (lapseRate X f))) ∧
    Wave.Converges (fun j => quantum j (.fork (DB r X) (DB r Y)))
      (form (SplitADM.shift (chart.br X Y))) :=
  ⟨(Laplace.cc f g).limit (Laplace.continuum_CC f g),
    (dc r X f).limit (continuum_DC r X f), shift_bracket r r X Y⟩

theorem brackets_centered (r : ℝ) (X Y : Vec R) (f g : R) :
    Wave.Converges (fun j => quantum j (.fork (C f) (C g))) (form (betaShift f g)) ∧
    Wave.Converges (fun j => quantum j (.fork (DB r X) (C f))) (form (normal (lapseRate X f))) ∧
    Wave.Converges (fun j => quantum j (.fork (DB r X) (DB r Y)))
      (form (SplitADM.shift (chart.br X Y))) :=
  ⟨(W.cc f g).limit (CC f g), (dc_centered r X f).limit (continuum_DC_centered r X f),
    shift_bracket r r X Y⟩

theorem shift_response (r s t : ℝ) (X Y : Vec R) (es : List E)
    (he : ∀ e ∈ es, Split.degree e ≤ 1) (u v : Grid.Poly Frequency Slot) :
    Tendsto (fun j => Grid.gram u (quantum j (probe (.fork (DB r X) (DB s Y)) es) v) -
      Grid.gram u (quantum j (probe (DB t (chart.br X Y)) es) v)) atTop (𝓝 0) :=
  W.response (dd_mixed r s X Y) (show W.Safe (DB t _) from trivial)
    ((continuum_DD_mixed r s X Y).trans (continuum t _).symm) es he u v

theorem bracket_response (r : ℝ) (X Y : Vec R) (f g : R) (es : List E)
    (he : ∀ e ∈ es, Split.degree e ≤ 1) (u v : Grid.Poly Frequency Slot) :
    Tendsto (fun j => Grid.gram u (quantum j (probe (.fork (CE f) (CE g)) es) v) -
      Grid.gram u (quantum j (probe (B f g) es) v)) atTop (𝓝 0) ∧
    Tendsto (fun j => Grid.gram u (quantum j (probe (.fork (DB r X) (CE f)) es) v) -
      Grid.gram u (quantum j (probe (CE (lapseRate X f)) es) v)) atTop (𝓝 0) ∧
    Tendsto (fun j => Grid.gram u (quantum j (probe (.fork (DB r X) (DB r Y)) es) v) -
      Grid.gram u (quantum j (probe (DB r (chart.br X Y)) es) v)) atTop (𝓝 0) :=
  ⟨Laplace.metric_response f g es he u v,
    W.response (dc r X f) (show W.Safe (CE _) from trivial)
      ((continuum_DC r X f).trans (Laplace.continuum _).symm) es he u v,
    shift_response r r r X Y es he u v⟩

theorem bracket_response_centered (r : ℝ) (X Y : Vec R) (f g : R) (es : List E)
    (he : ∀ e ∈ es, Split.degree e ≤ 1) (u v : Grid.Poly Frequency Slot) :
    Tendsto (fun j => Grid.gram u (quantum j (probe (.fork (C f) (C g)) es) v) -
      Grid.gram u (quantum j (probe (B f g) es) v)) atTop (𝓝 0) ∧
    Tendsto (fun j => Grid.gram u (quantum j (probe (.fork (DB r X) (C f)) es) v) -
      Grid.gram u (quantum j (probe (C (lapseRate X f)) es) v)) atTop (𝓝 0) ∧
    Tendsto (fun j => Grid.gram u (quantum j (probe (.fork (DB r X) (DB r Y)) es) v) -
      Grid.gram u (quantum j (probe (DB r (chart.br X Y)) es) v)) atTop (𝓝 0) :=
  ⟨W.metric_response f g es he u v,
    W.response (dc_centered r X f) (show W.Safe (C _) from trivial)
      (continuum_DC_centered r X f) es he u v, shift_response r r r X Y es he u v⟩

#print axioms spatial_form
#print axioms shift_bracket
#print axioms brackets
#print axioms brackets_centered
#print axioms shift_response
#print axioms bracket_response
#print axioms bracket_response_centered

end ADM.Split.EvenNode
