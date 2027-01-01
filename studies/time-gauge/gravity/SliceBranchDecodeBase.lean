import SliceBranchMeter
import SliceProperReport
import SliceMesh

/-! # One measurable table for branch, logarithmic scale and elapsed proper time -/
noncomputable section
namespace ADM.Slice.Branch
open Filter Set Quantum
open Quantum.Motion (Launch precision precision_pos)
open Quantum.Motion.Readout (pointer speed speed_pos decode decode_bound decode_spec pointer_cont)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {s c a p p₁ p₂ T ε T₁ T₂ ε₁ ε₂ η t raw : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}

/-- The tie at zero goes to the first of the two supplied candidate kicks. -/
def first (raw : ℝ) : Bool := decide (0 ≤ raw)

@[simp] theorem first_iff (raw : ℝ) : first raw = true ↔ 0 ≤ raw := by simp [first]

@[simp] theorem second_iff (raw : ℝ) : first raw = false ↔ raw < 0 := by simp [first]

theorem first_measurable : Measurable first := by
  have he : first = fun y : ℝ => if 0 ≤ y then true else false := by
    funext y
    split
    · exact (first_iff y).mpr (by assumption)
    · exact (second_iff y).mpr (lt_of_not_ge (by assumption))
  rw [he]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

/-- Nearest calibrated shear indication, restricted to the closed launch
interval even when the raw input is outside the classical range. -/
def branchScale (_q : Launch u a j p T ε γ) (y : ℝ) : ℝ :=
  decode T (pointer u a γ j) y

theorem branchScale_inside (q : Launch u a j p T ε γ) (y : ℝ) :
    |branchScale q y| ≤ T :=
  (decode_spec q.duration.le (pointer_cont q.segment j) y).1

theorem branchScale_measurable (q : Launch u a j p T ε γ) : Measurable (branchScale q) :=
  Mesh.decode_measurable q

variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)

/-- Undo the branch offset and factor of two, then use the selected table. -/
def scale (raw : ℝ) : ℝ :=
  if 0 ≤ raw then branchScale q₁ (2*raw-1) else branchScale q₂ (2*raw+1)

/-- The actual endpoint expansion stamp gives a gauge-free calibrated report. -/
def properTime (raw : ℝ) : ℝ :=
  if 0 ≤ raw then Proper.encode u γ₁ T₁ (scale q₁ q₂ raw)
  else Proper.encode u γ₂ T₂ (scale q₁ q₂ raw)

theorem scale_measurable : Measurable (scale q₁ q₂) := by
  unfold scale
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    ((branchScale_measurable q₁).comp (show Measurable (fun r : ℝ => 2*r-1) by fun_prop))
    ((branchScale_measurable q₂).comp (show Measurable (fun r : ℝ => 2*r+1) by fun_prop))

theorem properTime_measurable : Measurable (properTime q₁ q₂) := by
  unfold properTime
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    ((Proper.encode_continuous q₁).measurable.comp (scale_measurable q₁ q₂))
    ((Proper.encode_continuous q₂).measurable.comp (scale_measurable q₁ q₂))

theorem report_first (hr : 0 ≤ raw) :
    |scale q₁ q₂ raw| ≤ T₁ ∧
    ∀ b : Gauge u, properTime q₁ q₂ raw = Proper.τ b γ₁ (scale q₁ q₂ raw) := by
  have ht : |scale q₁ q₂ raw| ≤ T₁ := by
    rw [scale,if_pos hr]
    exact branchScale_inside q₁ _
  refine ⟨ht,fun b => ?_⟩
  rw [properTime,if_pos hr,Proper.encode_exact q₁ b ht]

theorem report_second (hr : raw < 0) :
    |scale q₁ q₂ raw| ≤ T₂ ∧
    ∀ b : Gauge u, properTime q₁ q₂ raw = Proper.τ b γ₂ (scale q₁ q₂ raw) := by
  have ht : |scale q₁ q₂ raw| ≤ T₂ := by
    rw [scale,if_neg hr.not_ge]
    exact branchScale_inside q₂ _
  refine ⟨ht,fun b => ?_⟩
  rw [properTime,if_neg hr.not_ge,Proper.encode_exact q₂ b ht]

#print axioms first_measurable
#print axioms scale_measurable
#print axioms properTime_measurable
#print axioms report_first
#print axioms report_second
end ADM.Slice.Branch
