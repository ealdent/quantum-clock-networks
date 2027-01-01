import GowdyVolumeUVRowDirect
import GowdyHistoryStrongData

/-! # A dense transported domain solving the instantaneous equation -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}

variable {y : Radiation}

def rowData (s a : ℝ) : Submodule ℂ State :=
  (regularHistory s).strongData (instantaneous s) a

theorem mem_rowData {x : State} : x ∈ rowData s a ↔
    Differentiable ℝ (orbit s a x) ∧
      ∀ b, (orbit s a x b,Complex.I • deriv (orbit s a x) b) ∈ instantaneous s b := Iff.rfl

theorem rowData_dense (s a : ℝ) : Dense (rowData s a : Set State) := by
  apply packet_dense
  intro v hv p
  obtain ⟨g,hg,_,he⟩ := global_packets s a hv p
  exact ⟨g,hg,fun N => ⟨mem_allData.mp (he N).1, fun t => packet_instant hv ((he N).2 t)⟩⟩

theorem rowData_restart (s a b : ℝ) (x : State) :
    orbit s a x b ∈ rowData s b ↔ x ∈ rowData s a := by
  rw [mem_rowData,mem_rowData,orbit_restart]

theorem instantaneous_dense (s a : ℝ) :
    Dense {x : State | ∃ y, (x,y) ∈ instantaneous s a} := by
  refine (rowData_dense s a).mono ?_
  intro x hx
  have hg := (mem_rowData.mp hx).2 a
  rw [orbit_self] at hg
  exact ⟨_,hg⟩

#print axioms rowData
#print axioms mem_rowData
#print axioms rowData_dense
#print axioms rowData_restart
#print axioms instantaneous_dense

end ADM.Gowdy.VolumeUV
