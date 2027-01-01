import GowdyVolumeMovFloorSupport

/-! # Moving-coordinate maximal subtraction on a finite physical rotor -/
noncomputable section
namespace ADM.Gowdy.VolumeMovFloor
open Filter Set
open VolumeGraph (Refines fixed)
open VolumeMoving (physical physicalT physicalV physicalSplit)
open VolumeRotor (lattice)
open VolumeProp (Model)
open VolumeConvex (Split)
open VolumeSubtract (Cut optimal ground ground_lower ground_nonneg ground_vector physical_nontrivial)
open VolumeAccel (mean mean_add mean_scale)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 280000
set_option maxRecDepth 3000

open VolumeFloor (primitive)
variable (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) {a b : ℝ}
local notation "A" => lattice N m δ η hbar

def rotorCut : Cut (physical A) :=
  letI := physical_nontrivial (N := N) (m := m) δ η hbar
  optimal (physical A)

def rate (t : ℝ) : ℝ := (rotorCut N m δ η hbar).amount t / (N:ℝ)^2

def scaled (t : ℝ) : ℝ := (rotorCut N m δ η hbar).action 0 t / (N:ℝ)^2

theorem rate_eq (t : ℝ) :
    rate N m δ η hbar t = ground (physical A) t / (N:ℝ)^2 := rfl

theorem rate_cont : Continuous (rate N m δ η hbar) :=
  (rotorCut N m δ η hbar).cont.div_const _

theorem scaled_eq : scaled N m δ η hbar = primitive (rate N m δ η hbar) := by
  funext t
  unfold rate
  rw [primitive,intervalIntegral.integral_div]
  rfl

theorem scaled_derivative (t : ℝ) :
    HasDerivAt (scaled N m δ η hbar) (rate N m δ η hbar t) t :=
  ((rotorCut N m δ η hbar).action_deriv 0 t).div_const _

theorem scaled_diff (a b : ℝ) :
    scaled N m δ η hbar b - scaled N m δ η hbar a =
      (rotorCut N m δ η hbar).action a b / (N:ℝ)^2 := by
  let d := rotorCut N m δ η hbar
  rw [scaled,scaled,← sub_div,Cut.action,Cut.action,Cut.action,
    intervalIntegral.integral_interval_sub_left
      (d.cont.intervalIntegrable 0 b) (d.cont.intervalIntegrable 0 a)]

theorem rate_nonneg (t : ℝ) : 0 ≤ rate N m δ η hbar t := by
  letI := physical_nontrivial (N := N) (m := m) δ η hbar
  rw [rate_eq]
  exact div_nonneg (ground_nonneg _ _) (sq_nonneg _)

theorem rate_mono : Monotone (rate N m δ η hbar) := by
  letI := physical_nontrivial (N := N) (m := m) δ η hbar
  intro x y h
  exact div_le_div_of_nonneg_right (comparison (physicalSplit A) h).1 (sq_nonneg _)

theorem rate_growth (hab : a ≤ b) :
    rate N m δ η hbar b ≤ Real.exp (2*(b-a)) * rate N m δ η hbar a := by
  letI := physical_nontrivial (N := N) (m := m) δ η hbar
  rw [rate_eq,rate_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (comparison (physicalSplit A) hab).2 (sq_nonneg _)

theorem rate_concave :
    ConcaveOn ℝ (Ioi (0:ℝ)) (fun r => rate N m δ η hbar (Real.log r/2)) := by
  letI := physical_nontrivial (N := N) (m := m) δ η hbar
  exact concave (physicalSplit A) (N:ℝ)

theorem rate_slope {c D : ℝ} (hab : a ≤ b) (hD : rate N m δ η hbar b ≤ D)
    (hc : ∀ x : fixed A, ‖x‖ = 1 → (⟪x,physicalT A x⟫_ℂ).re ≤ D * (N:ℝ)^2 →
      c * (N:ℝ)^2 ≤ (⟪x,physicalV A x⟫_ℂ).re) :
    c * (Real.exp (2*b) - Real.exp (2*a)) ≤ rate N m δ η hbar b - rate N m δ η hbar a := by
  letI := physical_nontrivial (N := N) (m := m) δ η hbar
  exact slope (physicalSplit A) (Nat.cast_pos.mpr (NeZero.pos N)) hab hD hc

theorem rate_upper (hδ : 0 < δ) (hη : 0 < η) (t : ℝ) :
    rate N m δ η hbar t ≤ VolumeMoving.cost hbar t := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h := (rotorCut N m δ η hbar).le t (VolumeTrial.state N m δ η hbar)
  rw [VolumeTrial.state_norm,one_pow,mul_one] at h
  exact (div_le_iff₀ (sq_pos_of_pos hn)).mpr
    (h.trans (VolumeMoving.state_bound N m hbar t hδ hη))

theorem rate_control (hδ : 0 < δ) (hη : 0 < η) :
    VolumeSmooth.Controlled (VolumeTrial.cost hbar 0) (rate N m δ η hbar) :=
  ⟨rate_nonneg _ _ _ _ _,(rate_upper N m δ η hbar hδ hη 0).trans_eq
    (VolumeMoving.cost_zero _),rate_mono _ _ _ _ _,fun h => rate_growth N m δ η hbar h⟩

#print axioms rotorCut
#print axioms rate
#print axioms scaled
#print axioms rate_eq
#print axioms rate_cont
#print axioms scaled_eq
#print axioms scaled_derivative
#print axioms scaled_diff
#print axioms rate_nonneg
#print axioms rate_mono
#print axioms rate_growth
#print axioms rate_concave
#print axioms rate_slope
#print axioms rate_upper
#print axioms rate_control
end ADM.Gowdy.VolumeMovFloor
