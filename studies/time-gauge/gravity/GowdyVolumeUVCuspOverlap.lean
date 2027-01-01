import GowdyVolumeUVCuspDistance
import GowdyVolumeUVLog

/-! # Bring both vacua back to a common reference slice -/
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

variable {k a b A σ : ℝ}

theorem moved_unit (k a b : ℝ) : ‖tower k a b Ω‖ = 1 :=
  ((tower k a b).norm_map _).trans vacuum_unit

theorem survival_mem (k a b : ℝ) : survival k a b ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  have he := outside_sq vacuum_unit (tower k a b Ω)
  rw [moved_unit,one_pow] at he
  exact sub_nonneg.mp (he ▸ sq_nonneg _ : 0 ≤ 1 - ‖⟪Ω,tower k a b Ω⟫_ℂ‖^2)

def rayLoss (k A h : ℝ) : ℝ := ‖outside Ω (tower k (A+h) A Ω)‖

theorem pulled_loss (k A a b : ℝ) :
    ‖outside (tower k a A Ω) (tower k b A Ω)‖^2 = 1 - survival k a b := by
  rw [outside_sq (moved_unit ..),moved_unit,one_pow,← (tower k A b).inner_map_map,
    tower_comp,tower_comp,tower_self,← inner_conj_symm (tower k a b Ω) Ω,Complex.norm_conj]
  rfl

theorem rayLoss_sq (k A h : ℝ) : rayLoss k A h ^ 2 = 1 - survival k A (A+h) := by
  have he := pulled_loss k A A (A+h)
  rw [tower_self] at he
  exact he

theorem rayLoss_compare (k A a b : ℝ) :
    |rayLoss k A a - rayLoss k A b|^2 ≤ 1 - survival k (A+a) (A+b) := by
  rw [← pulled_loss k A]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (outside_dist vacuum_unit (moved_unit ..) (moved_unit ..)) _

theorem cutIndex_bounds {h : ℝ} (hp : 0 < |h|) (hh : |h| ≤ 1) :
    0 < cutIndex h ∧ |h| ≤ 1/(cutIndex h : ℝ) ∧ 1/(cutIndex h : ℝ) ≤ 2*|h| := by
  have hm : 0 < cutIndex h := Nat.floor_pos.mpr ((one_le_div hp).mpr hh)
  have hc : 0 < (cutIndex h : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨hm,(le_one_div hp hc).mpr (Nat.floor_le (by positivity)),
    (one_div_le hc (by positivity)).mpr ?_⟩
  have ha : 1/|h| < (cutIndex h : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : (1:ℝ) ≤ cutIndex h := by exact_mod_cast hm
  rw [show 1/(2*|h|) = (1/|h|)/2 by ring]
  linarith

#print axioms moved_unit
#print axioms survival_mem
#print axioms rayLoss
#print axioms pulled_loss
#print axioms rayLoss_sq
#print axioms rayLoss_compare
#print axioms cutIndex_bounds

end ADM.Gowdy.VolumeUV
