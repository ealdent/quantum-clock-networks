import Formal.ClockLampFilterNodes

/-!
The integer candidates give unit-disk nodes within a
billionth of the true advances, accounting separately for
frequency isolation, Taylor remainder and rounding.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampDirection

variable {e : Edge} (j : e ∈ lines)
include j

theorem short : |approx e| ≤ 6 := by
  obtain ⟨_,_,x,y,l,r⟩ := margins e j
  have m : 0 < (mesh:ℝ) := by exact_mod_cast mesh_pos
  rw [approx,abs_le,le_div_iff₀ m,div_le_iff₀ m]
  have a : -6*mesh ≤ residue e ∧ residue e ≤ 6*mesh := by
    unfold mesh
    omega
  exact_mod_cast a

theorem close : |angle e-approx e| ≤ 1/10^11 := by
  have m : 0 < (mesh:ℝ) := by exact_mod_cast mesh_pos
  have g : (mesh:ℝ)*(angle e-approx e) = (mesh:ℝ)*angle e-residue e := by
    rw [mul_sub,approx,mul_div_cancel₀ _ m.ne']
  have b := roundoff e j
  rw [← g,abs_mul,abs_of_pos m] at b
  unfold mesh at b
  push_cast at b
  linarith

theorem rounded :
    ‖WindowCert.expansion 32 (approx e) - frac (node e) Q‖ ≤ 1/10^10 := by
  have d := LampFilter.dist
    (mul_pos (Int.natCast_pos.mpr (Nat.factorial_pos 32)) (pow_pos mesh_pos 32)) Q_pos (by norm_num : (0:ℤ) < 10^10) (table e j).2
  rw [phase _ mesh_pos] at d
  norm_num [approx] at d ⊢
  exact d

theorem accurate {a h : ℝ} (p : a*h = 864/125) :
    ‖rotation (frequency a e) h - frac (node e) Q‖ ≤ 1/10^9 := by
  rw [representative p,rotation,mul_one]
  have u := (WindowCert.phase_error (angle e) (approx e)).trans (close j)
  have v := WindowCert.tail 32 (short j) (by norm_num)
  exact (WindowCert.across (WindowCert.across u v) (rounded j)).trans
    (by norm_num [Nat.factorial])

end ClockNetwork.LampFilter
