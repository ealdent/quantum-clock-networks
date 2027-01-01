import RetardedProperLimit
import HalfClassificationQuartic

/-! # Sharp volume expansion for a mass and quartic scalar coupling -/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


open Filter
open scoped Topology

theorem quartic_first (m c Λ : ℝ) :
    (Half.effective (.quartic m c) Λ).slope =
    constR L (m^2)*scalar + constR L (c/6)*(scalar*scalar*scalar) := by
  apply region.extForm
  intro z
  apply eval_ext
  intro x
  rw [Half.Classification.quartic_slope]
  have h (r : ℝ) : eval x (region.read z (constR L r)) = r := rfl
  simp only [map_add,map_mul,h,read_scalar]
  ring

private theorem shift_scalar (z : Q) : region.velocity z scalar (pack (0,1)) = 1 := by
  rw [velocity_scalar,project_pack _ (fun _ _ => rfl),unpack_pack]

theorem quartic_second (m c Λ : ℝ) :
    (Chern.nextInteraction (Half.effective (.quartic m c) Λ)).slope =
      constR L (m^2) + constR L (c/2)*(scalar*scalar) := by
  change region.linearChange (pack (0,1)) _ = _
  rw [quartic_first]
  apply region.extForm
  intro z
  rw [Region.read_change]
  apply eval_ext
  intro x
  have h (r : ℝ) : eval x (region.read z (constR L r)) = r := rfl
  simp only [Region.velocity_add,Region.velocity_mul,Region.velocity_real,shift_scalar,
    map_mul,map_add,map_zero,map_one,h]
  ring

theorem quartic_third (m c Λ : ℝ) :
    (Chern.nextInteraction (Chern.nextInteraction (Half.effective (.quartic m c) Λ))).slope =
      constR L c * scalar := by
  change region.linearChange (pack (0,1)) (Chern.nextInteraction _).slope = _
  rw [quartic_second]
  apply region.extForm
  intro z
  rw [Region.read_change]
  apply eval_ext
  intro x
  have h (r : ℝ) : eval x (region.read z (constR L r)) = r := rfl
  simp only [Region.velocity_add,Region.velocity_mul,Region.velocity_real,shift_scalar,
    map_mul,map_add,map_zero,map_one,h]
  ring

theorem quartic_frequency (m c Λ : ℝ) :
    frequencySq (Half.effective (.quartic m c) Λ) = m^2 - 3*Λ/8 := by
  rw [frequencySq,mass,quartic_second]
  have h (r : ℝ) : eval 0 (region.read (flat 0) (constR L r)) = r := rfl
  simp only [read_sub,map_sub,map_add,map_mul,map_one,map_pow,read_scalar,flat_phi,map_zero,
    Half.Classification.quartic_read,Half.Classification.potential,coeff,h]
  ring

theorem quartic_linear (m c Λ : ℝ) :
    linearCoefficient (Half.effective (.quartic m c) Λ) = 0 := by
  rw [linearCoefficient_eq,quartic_third,Half.Classification.quartic_slope]
  simp only [map_mul,read_scalar,flat_phi,map_zero]
  ring

theorem quartic_limit (m c Λ : ℝ) (z : Q) (f k : R) :
    Tendsto (fun t => proper (.quartic m c) Λ (path z t) f k) atTop
      (𝓝 (((m^2 - 3*Λ/8) * avg (f*k) : ℝ) : ℂ)) := by
  rw [← quartic_frequency m c Λ]
  exact proper_limit _ _ _ _ _

theorem quartic_correction (m c Λ : ℝ) (z : Q) (f k : R) :
    Tendsto (fun t => Real.exp (4/3*t) * ((proper (.quartic m c) Λ (path z t) f k).re -
      (m^2 - 3*Λ/8) * avg (f*k))) atTop (𝓝 (correction z f k)) := by
  rw [← quartic_frequency m c Λ]
  exact correction_limit_of_even _ _ _ _ _ (quartic_linear _ _ _)

#print axioms quartic_third
#print axioms quartic_frequency
#print axioms quartic_limit
#print axioms quartic_correction
end ADM.Quantum.Retarded
