import YamabeTransport
import ShapeCovariance

/-! A complete nonuniform family of finite pullbacks. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open Shear
open ShapeTime (shearShift shear_generated shear_tracks)

def shearing (p : Profile) : ℝ → Vec R := fun _ => shearShift p

theorem shear_moves (p : Profile) (z : Q) : Moves (shearing p) (fun t => pull p t z) :=
  fun t => shear_generated p z t 0

theorem shear_covers (p : Profile) : Covers (shearing p) := by
  intro t y
  refine ⟨fun s => Shear.flow p (-s) (Shear.flow p t y),?_,shear_tracks p _⟩
  simp only [Shear.flow_add,add_neg_cancel,Shear.flow_zero]

theorem shear_carries (p : Profile) : Carries (shearing p) :=
  scalar_carrier (fun z t => pull p t z) (shear_moves p) (pull_zero p)

variable {z : Q}

theorem shear_admits (p : Profile) (hz : Admits z) (s : ℝ) : Admits (pull p s z) :=
  (shear_moves p z).admits (shear_covers p) (shear_carries p) (by simpa only [pull_zero] using hz) s

theorem shear_clock (p : Profile) (hz : Admits z) (s r : ℝ) :
    clock r (pull p s z) = move p s (clock r z) := by
  apply eval_ext
  intro x
  have e := (shear_moves p z).clock_finite (shear_covers p) (shear_carries p)
    (by simpa only [pull_zero] using hz) (x:=fun t => Shear.flow p (-t) (Shear.flow p s x))
    (shear_tracks p _) r s
  simpa only [Shear.flow_add,add_neg_cancel,neg_zero,add_zero,Shear.flow_zero,
    pull_zero,move_eval] using e

theorem shear_reference (p : Profile) (hz : Admits z) (s : ℝ) :
    reference (pull p s z) = move p s (reference z) := by
  apply eval_ext
  intro x
  have e := congrArg (eval x) (shear_clock p hz s 1)
  rw [move_eval,clock_densities,clock_densities,map_smul,map_smul,map_sub,map_sub,
    smul_eq_mul,smul_eq_mul,ShapeTime.log_eval (g_positive _),
    ShapeTime.log_eval (g_positive z),pull_volume,move_eval] at e
  have h := mul_left_cancel₀ (show ((2:ℝ)*1)⁻¹ ≠ 0 by norm_num) e
  have v := sub_right_injective h
  rw [ShapeTime.log_eval (g_positive _),ShapeTime.log_eval (g_positive _)] at v
  have h0 := congrArg Real.exp v
  rw [Real.exp_log (g_positive _ _),Real.exp_log (g_positive _ _)] at h0
  rw [move_eval]
  apply (sq_eq_sq₀ (reference_pos _ _).le (reference_pos _ _).le).mp
  rw [← map_pow,← map_pow,reference_sq,reference_sq]
  exact h0

theorem shear_reading (p : Profile) (hz : Admits z) (s r : ℝ) :
    reading r (pull p s z) = reading r z := by
  simpa only [pull_zero] using (shear_moves p z).mean (shear_covers p) (shear_carries p)
    (by simpa only [pull_zero] using hz) r s

#print axioms shear_admits
#print axioms shear_clock
#print axioms shear_reference
#print axioms shear_reading
end ADM.Quantum.Yamabe
