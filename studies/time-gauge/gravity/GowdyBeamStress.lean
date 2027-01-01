import GowdyBeamClock

/-! # Recovering the nonlinear gravitational defect by two time-local effects -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (low high gamma effective J beam einstein)

variable {A : ℝ}

/-- Equal diagonal entries and an independent signed flux in the two-dimensional
    base. Neither the sign nor the scale of the current is put into the readout. -/
def response (i j : Four) (E P : ℝ) :=
  if i.val < 2 ∧ j.val < 2 then (if i = j then E else P) else 0

def stress (h : ℝ) (t : Time) (x : fixed) (i j : Four) :=
  response i j (energyRead h (idx h+1) t x) (fluxRead h (idx h+1) t x)/(2*t.val)

theorem response_limit (hA : 0 < A) (t : Time) (i j : Four) :
    Tendsto (fun h => stress h t (ψ A h t) i j) small
      (𝓝 (response i j (J A) (-J A)/(2*t.val))) := by
  unfold stress response
  split_ifs
  · exact (high_energy hA t).div_const _
  · exact (high_flux hA t).div_const _
  · exact tendsto_const_nhds

theorem response_beam (q : ℝ) (i j : Four) : response i j q (-q) = q * beam i * beam j := by
  fin_cases i <;> fin_cases j <;> simp [response,beam]

theorem measurable_stress (hA : 0 < A) (t : Time) (i j : Four) (x : ℝ) :
    Tendsto (fun h => stress h t (ψ A h t) i j) small
      (𝓝 (einstein (low A).q (effective A) i j (t.val,x))) := by
  rw [Defect.effective_einstein A _ (show 0 < (t.val,x).1 from t.property) i j]
  have hl := response_limit hA t i j
  rw [response_beam,J] at hl
  convert hl using 2
  dsimp only
  ring

theorem tested (hA : 0 < A) (t : Time) (i j : Four) {w : Field} (hw : Smooth1 w)
    (a b : ℝ) :
    Tendsto (fun h => (∫ x in a..b, w (t.val,x) * Defect.source A (idx h) i j (t.val,x)) -
      (∫ x in a..b, w (t.val,x)) * stress h t (ψ A h t) i j) small (𝓝 0) := by
  have he := ((Defect.backreaction A i j).slice hw a b t.property).comp idx_limit
  have hc : (∫ x in a..b, w (t.val,x) * einstein (low A).q (effective A) i j (t.val,x)) =
      (∫ x in a..b, w (t.val,x)) * einstein (low A).q (effective A) i j (t.val,0) := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [Defect.effective_einstein A (t.val,x) t.property i j,
      Defect.effective_einstein A (t.val,0) t.property i j]
  rw [hc] at he
  simpa only [sub_self,Function.comp_apply] using
    he.sub ((measurable_stress hA t i j 0).const_mul (∫ x in a..b, w (t.val,x)))

#print axioms measurable_stress
#print axioms tested

end ADM.Gowdy.Beam
