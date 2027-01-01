import SplitCrossBase

/-! # The two ordered shift variations on a family of exact data -/
noncomputable section
namespace ADM.Split.CrossTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat EvenNode TransverseShift
open Dispersion (Axial)
open AxialData
open ShiftFlow (vary)
variable {n : ℕ} {u v : R} {a f w : Cell n → ℝ}

def weight (a : Cell n → ℝ) (x : Cell n) := (1/2 + a x)^2
def testData (a : Cell n → ℝ) := data 1 a 0 1

theorem weight_axial (ha : Axial a) : Axial (weight a) := by
  intro x y e
  simp only [weight,ha x y e]

theorem component (a : Cell n → ℝ) (x : Cell n) :
    momentumAt (testData a) x 1 1 = weight a x := by
  rw [testData,momentumAt_data]
  change 1 * ((1/2:ℝ) * solve 1 (a x) 0 + a x) = (1/2 + a x)^2
  rw [solve]
  ring

def moment (f w : Cell n → ℝ) := mean n (f * (D n w * D n w))

theorem parts (hf : Axial f) (w : Cell n → ℝ) :
    mean n (fun x => f x * (2 * w x * D n (D n w) x + 4 * D n w x * D n w x)) =
      2 * moment f w := by
  have h := mean_gridDiff n 1 r1 (f*w) (D n w)
  rw [times hf (by decide), mul_assoc f (gridDiff n 1 r1 w)] at h
  have he : (fun x => f x * (2 * w x * D n (D n w) x + 4 * D n w x * D n w x)) =
      (2:ℝ) • ((f*w)*D n (D n w)) + (4:ℝ) • (f * (D n w * D n w)) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,moment,h]
  ring

theorem forward (ha : Axial a) (hf : Axial f) (hw : Across w) (o : Near)
    (ho : Still n (o.steps n)) :
    mean n (density (testData a) o (f*w) w) = 2 * moment (weight a * f) w := by
  rw [←parts (axial_mul (weight_axial ha) hf)]
  apply congrArg (mean n)
  funext x
  simp only [TransverseShift.density,component,other hw (i:=0) (by decide),map_zero,Pi.zero_apply,
    times hf (i:=1) (by decide),shifted ho (across_diff hw),shifted ho (across_diff (across_diff hw)),
    Pi.mul_apply]
  ring

theorem reverse (ha : Axial a) (hf : Axial f) (hw : Across w) (o : Near)
    (ho : Still n (o.steps n)) :
    mean n (density (testData a) o w (f*w)) =
      2 * moment (weight a * T n (o.steps n) f) w := by
  rw [←parts (axial_mul (weight_axial ha) (axial_shift hf _))]
  apply congrArg (mean n)
  funext x
  simp only [TransverseShift.density,component,other hw (i:=0) (by decide),Pi.zero_apply,
    times hf (i:=1) (by decide),move_mul,shifted ho (across_diff hw),
    shifted ho (across_diff (across_diff hw)),Pi.mul_apply]
  ring

#print axioms weight_axial
#print axioms component
#print axioms parts
#print axioms forward
#print axioms reverse

end ADM.Split.CrossTest
