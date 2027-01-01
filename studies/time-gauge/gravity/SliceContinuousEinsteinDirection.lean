import SliceContinuousEinsteinJoint

/-! # A single spatial inverse-metric entry recovers the full anisotropy label -/
noncomputable section
namespace ADM.Slice.ContinuousMeter.EinsteinBand
open Filter Set Quantum
open scoped Topology ContDiff Matrix
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusModuli (Hom)
open Quantum.Osgood (staticState)
open Quantum.Osgood.Static (history)
open Quantum.TorusAtlas.Homogeneous (RegularAt path_regular)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1600000

variable {s c a r t : ℝ} {u : Atlas s c} {e : Hom}

theorem base_space (x : X) : base.2 x = (0,x) := horizontal_space 0 0 x

theorem direction_apply (x : X) : direction x = x 0 := rfl

theorem direction_ne : direction ≠ 0 := by
  intro he
  have hx := direction_apply (fun _ => 1)
  rw [he,ContinuousLinearMap.zero_apply] at hx
  exact zero_ne_one hx

theorem row_zero (w : Window u a) (b : Gauge u) (ξ : Label a) (x : X) :
    (frames w b ξ).g base.1 (base.2 x) (base.2 (Pi.single 0 1)) =
      direction x * (Real.exp (2*s) * (1 + (ξ:ℝ) * (Real.sqrt 2/2))) := by
  rw [base_space,base_space]
  change familyMetric b ξ (0,0) (0,x) (0,Pi.single 0 1) = _
  have hξ := in_band w ξ
  rw [shape_norm] at hξ
  rw [line_formula w b hξ (by simpa using w.pos)]
  simp [direction_apply,Fin.sum_univ_three,factor,TorusModuli.matrix,shape,Pi.single_apply]

theorem direction_product (w : Window u a) (b : Gauge u) (ξ : Label a) :
    direction ((frames w b ξ).up base direction) *
      (Real.exp (2*s) * (1 + (ξ:ℝ) * (Real.sqrt 2/2))) = 1 := by
  rw [← row_zero w b ξ,(frames w b ξ).raise base (common w b ξ) direction,
    direction_apply,Pi.single_eq_same]

theorem direction_eval (w : Window u a) (b : Gauge u) (ξ : Label a) :
    direction ((frames w b ξ).up base direction) =
      (Real.exp (2*s) * (1 + (ξ:ℝ) * (Real.sqrt 2/2)))⁻¹ :=
  eq_inv_of_mul_eq_one_left (direction_product w b ξ)

theorem direction_continuous (w : Window u a) (b : Gauge u) :
    Continuous (fun ξ => direction ((frames w b ξ).up base direction)) := by
  simp only [direction_eval]
  apply Continuous.inv₀ (by fun_prop)
  intro ξ
  have hξ : 0 ≤ (ξ:ℝ) := ξ.property.1
  positivity

theorem direction_injective (w : Window u a) (b : Gauge u) :
    Function.Injective (fun ξ => direction ((frames w b ξ).up base direction)) := by
  intro ξ η he
  simp only [direction_eval] at he
  apply Subtype.ext
  exact mul_right_cancel₀ (by positivity : Real.sqrt 2/2 ≠ 0)
    (add_left_cancel (mul_left_cancel₀ (Real.exp_pos _).ne' (inv_injective he)))

theorem realizes (w : Window u a) (b : Gauge u) :
    ∃ r : Tilt (Label a), r.Realizes (frames w b) base (axis c) direction ∧
      Function.Injective r.m := by
  obtain ⟨r,hr⟩ := exists_tilt (frames w b) (common w b) (normal w b)
    (joint_open w b) direction (direction_continuous w b)
  refine ⟨r,hr,?_⟩
  intro ξ η he
  rw [hr.initial ξ,hr.initial η] at he
  exact direction_injective w b he

#print axioms direction_continuous
#print axioms direction_eval
#print axioms direction_injective
#print axioms realizes
end ADM.Slice.ContinuousMeter.EinsteinBand
