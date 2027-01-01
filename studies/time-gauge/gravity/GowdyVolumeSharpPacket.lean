import GowdyVolumeSharpEnergy

/-! # Uniform reciprocal energy for packets with quadratic initial wave energy -/
noncomputable section
namespace ADM.Gowdy.VolumeSharp
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape
open VolumePack VolumeTravel VolumeGraph
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {v : E} {x z : Kin E} {s h t D H : ℝ}

def ceiling (D h : ℝ) := Real.exp (4*h) * (3*D+2)

theorem ceiling_pos (hD : 0 ≤ D) (h : ℝ) : 0 < ceiling D h := by
  unfold ceiling
  positivity

variable {N : ℕ} [NeZero N] (A : Lattice N E)

theorem wave_bound (hh : 0 ≤ h) (ht : t ≤ h) (hD : 0 ≤ D)
    (hs : 0 < s) {k : ℝ} (hk : s ≤ k)
    (v : fixed A) (hn : ‖v‖ = 1) (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) :
    (⟪U (physical A) k 0 t v,(physical A).C t (U (physical A) k 0 t v)⟫_ℂ).re ≤
      k^2 * (ceiling D h * ‖v‖^2) := by
  have hp := VolumeEnvelope.physical_window A (hs.trans_le hk).ne' hh
    (show t - 0 ≤ h by simpa using ht) v
  have hm := hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hk 2) hD)
  refine hp.trans ?_
  unfold ceiling
  rw [hn]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 3)) le_rfl)
    (Real.exp_pos (4*h)).le).trans_eq ?_
  ring

theorem packet_bound (hh : 0 ≤ h) (ht : t ≤ h) (hD : 0 ≤ D) (hs : 0 < s)
    (v : fixed A) (hn : ‖v‖ = 1) (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2)
    {z : Kin (fixed A)} (hz : TimesK z (X v s)) :
    VolumeTravel.energy (physical A) z t ≤ ceiling D h := by
  have hp := (ceiling_pos hD h).le
  rw [← mul_one (ceiling D h),← one_pow 2,← X_unit hn s]
  apply energy_le (physical A) hp hz
  filter_upwards [X_ae v s] with k hk
  rw [hk]
  split_ifs with he
  · exact wave_bound A hh ht hD hs he.1 v hn hi
  · simp

#print axioms ceiling
#print axioms ceiling_pos
#print axioms wave_bound
#print axioms packet_bound

end ADM.Gowdy.VolumeSharp
