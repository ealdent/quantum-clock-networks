import SplitAxialLift
import SplitADMVelocity
import GowdyAxialSlice

/-! # Area, orientation and initial momentum in the polarized areal chart -/
noncomputable section
namespace ADM.Split.Areal
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped ContDiff
open SplitADM Repeat
open AxialData (Longitudinal)
open Gowdy (Field)
variable {p t : ℝ} {a : R}

def scale (p t : ℝ) := |t * p|
def start (p t : ℝ) := (scale p t)⁻¹
def orient (p t : ℝ) : ℝ := if 0 < t * p then -1 else 1
def epoch (p t τ : ℝ) := start p t + orient p t * τ

theorem scale_pos (hp : p ≠ 0) (ht : t ≠ 0) : 0 < scale p t := abs_pos.mpr (mul_ne_zero ht hp)

theorem start_pos (hp : p ≠ 0) (ht : t ≠ 0) : 0 < start p t := inv_pos.mpr (scale_pos hp ht)

theorem scale_start (hp : p ≠ 0) (ht : t ≠ 0) : scale p t * start p t = 1 :=
  mul_inv_cancel₀ (scale_pos hp ht).ne'

theorem signed_scale (p t : ℝ) : orient p t * scale p t = -(t * p) := by
  unfold orient scale
  split
  · next h => rw [abs_of_pos h,neg_one_mul]
  · next h => rw [abs_of_nonpos (not_lt.mp h),one_mul]

theorem orient_sq (p t : ℝ) : orient p t ^ 2 = 1 := by
  unfold orient
  split <;> norm_num

theorem area_parameter (hp : p ≠ 0) (ht : t ≠ 0) (τ : ℝ) :
    scale p t * epoch p t τ = 1 - t * p * τ := by
  rw [epoch,mul_add,scale_start hp ht,←mul_assoc,mul_comm (scale p t),signed_scale]
  ring

theorem domain (hp : p ≠ 0) (ht : t ≠ 0) (τ : ℝ) :
    0 < epoch p t τ ↔ 0 < 1 - t * p * τ := by
  rw [←area_parameter hp ht]
  exact (mul_pos_iff_of_pos_left (scale_pos hp ht)).symm

/-- The reduced initial canonical momentum on the spatial cover. -/
def profile (p : ℝ) (a : R) (x : ℝ) := 1 + 2 * eval (x • axis 0) a / p

theorem profile_smooth (p : ℝ) (a : R) : ContDiff ℝ ∞ (profile p a) :=
  contDiff_const.add ((contDiff_const.mul ((TorusSpace.smooth a).comp
    (contDiff_id.smul contDiff_const))).div_const p)

theorem profile_periodic (p : ℝ) (a : R) : Function.Periodic (profile p a) (2 * Real.pi) := by
  intro x
  have h : eval (x • axis 0 + (2 * Real.pi) • axis 0) a = eval (x • axis 0) a :=
    TorusSpace.periodic a 0 _
  rw [profile,add_smul,h]
  rfl

theorem profile_eval (ha : Longitudinal a) (p : ℝ) (x : Point) :
    profile p a (x 0) = 1 + 2 * eval x a / p := by
  rw [profile,ha _ x (by simp [axis])]

theorem profile_ne (hp : p ≠ 0) (ha : Longitudinal a)
    (hv : ∃ x y, eval x a ≠ eval y a) : ∃ x y, profile p a x ≠ profile p a y := by
  obtain ⟨x,y,h⟩ := hv
  refine ⟨x 0,y 0,?_⟩
  rw [profile_eval ha,profile_eval ha]
  intro he
  exact h (mul_left_cancel₀ two_ne_zero ((div_left_inj' hp).mp (add_left_cancel he)))

#print axioms scale_pos
#print axioms start_pos
#print axioms scale_start
#print axioms signed_scale
#print axioms orient_sq
#print axioms area_parameter
#print axioms domain
#print axioms profile_smooth
#print axioms profile_periodic
#print axioms profile_eval
#print axioms profile_ne

end ADM.Split.Areal
