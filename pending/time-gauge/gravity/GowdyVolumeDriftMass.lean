import GowdyVolumeDriftPhase

/-! # A uniform bound on the position law for a narrow carrier -/
noncomputable section
namespace ADM.Gowdy.VolumeDrift
open History Filter MeasureTheory Set VolumeFlow VolumePack VolumeTight
open ArealFourier (fourier)
open ArealFree (W)
open Weyl (phase)
open VolumeSubtract (mass run)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x y : Kin E} {s t c d k : ℝ}


theorem translated_mass (s t c : ℝ) (x : Kin E) :
    mass c (translated s t x) = mass (c-t/s^2) x := by
  rw [translated,mass,mass,map_smul,map_smul,norm_smul,Weyl.phase_norm,one_mul,
    ← VolumeShift.shift_fourier,left_shift,LinearIsometryEquiv.norm_map]

theorem mass_diff (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (c : ℝ) :
    |mass c x - mass c y| ≤ 2 * ‖x-y‖ := by
  simpa only [VolumeEscape.below,slice_zero,mass] using
    VolumeEscape.below_difference (VolumeSubtract.scalar E) hx hy 0 c

theorem mass_lipschitz (hx : OnInterval s x) (hn : ‖x‖ ≤ 1) (a b : ℝ) :
    |mass a x - mass b x| ≤ |a-b| / (2*Real.pi) := by
  have aux (p q : ℝ) (h : q ≤ p) :
      |mass p x - mass q x| ≤ |p-q| / (2*Real.pi) := by
    have he := hx.below_bound (VolumeSubtract.scalar E) 0 h
    rw [VolumeEscape.below,VolumeEscape.below,slice_zero] at he
    rw [abs_of_nonneg (sub_nonneg.mpr (mass_mono x h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact he.trans (mul_le_of_le_one_right
      (div_nonneg (sub_nonneg.mpr h) (by positivity))
      (pow_le_one₀ (norm_nonneg _) hn))
  rcases le_total b a with h|h
  · exact aux _ _ h
  rw [abs_sub_comm (mass a x),abs_sub_comm a]
  exact aux _ _ h

theorem mass_bound (hs : 0 < s) (hx : OnInterval s x) (hn : ‖x‖ ≤ 1) (t c : ℝ) :
    |mass c (run t x) - mass (c-t/s^2) x| ≤ 2*|t/s^2| / s := by
  have h₁ : ‖run t x‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hn
  have h₂ : ‖translated s t x‖ ≤ 1 := by rw [translated_norm]; exact hn
  rw [← translated_mass]
  refine (mass_diff h₁ h₂ c).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((run_bound hs hx t).trans
    (mul_le_of_le_one_right (by positivity) hn)) (by norm_num)

theorem mass_approx (hs : 0 < s) (hx : OnInterval s x) (hn : ‖x‖ ≤ 1) (t d c : ℝ) :
    |mass c (run t x) - mass (c-d) x| ≤
      2*|t/s^2| / s + |t/s^2-d| / (2*Real.pi) := by
  refine (abs_sub_le _ (mass (c-t/s^2) x) _).trans (add_le_add (mass_bound hs hx hn t c) ?_)
  have he := mass_lipschitz hx hn (c-t/s^2) (c-d)
  rw [show c-t/s^2-(c-d) = d-t/s^2 by ring,abs_sub_comm d] at he
  exact he

theorem mass_compare (hs : 0 < s) (hx : OnInterval s x) (hn : ‖x‖ ≤ 1) (d c : ℝ) :
    |mass c (run (d*s^2) x) - mass (c-d) x| ≤ 2*|d| / s := by
  have he := mass_bound hs hx hn (d*s^2) c
  rw [show d*s^2/s^2 = d by field_simp] at he
  exact he

theorem test_upper (hs : 0 < s) (hx : OnInterval s x) (hn : ‖x‖ ≤ 1)
    (h : d ≤ t/s^2) (c : ℝ) :
    mass c (run t x) ≤ mass (c-d) x + 2*|d| / s := by
  have he : d*s^2 ≤ t := (le_div_iff₀ (sq_pos_of_pos hs)).mp h
  exact (VolumeSubtract.mass_antitone c x he).trans (by
    linarith only [(abs_le.mp (mass_compare hs hx hn d c)).2])

theorem test_lower (hs : 0 < s) (hx : OnInterval s x) (hn : ‖x‖ ≤ 1)
    (h : t/s^2 ≤ d) (c : ℝ) :
    mass (c-d) x - 2*|d| / s ≤ mass c (run t x) := by
  have he : t ≤ d*s^2 := (div_le_iff₀ (sq_pos_of_pos hs)).mp h
  exact le_trans (by linarith only [(abs_le.mp (mass_compare hs hx hn d c)).1])
    (VolumeSubtract.mass_antitone c x he)


#print axioms translated_mass
#print axioms mass_diff
#print axioms mass_lipschitz
#print axioms mass_bound
#print axioms mass_approx
#print axioms mass_compare
#print axioms test_upper
#print axioms test_lower
end ADM.Gowdy.VolumeDrift
