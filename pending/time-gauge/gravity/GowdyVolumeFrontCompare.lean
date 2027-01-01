import GowdyVolumeFrontCone
import GowdyVolumeEscapeTail

/-! # Uniformity under errors in speed and state -/
noncomputable section
namespace ADM.Gowdy.VolumeFront
open History Filter MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape
open VolumeCurrent VolumePack
open ArealFourier (fourier)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z : Kin E} {a b t c s D R : ℝ}

variable (A : Model E)

theorem slope (hx : OnInterval s x) (hn : ‖x‖ = 1) (t q r : ℝ) :
    below A x t q ≤ below A x t r + |q-r|/(2*Real.pi) := by
  rcases le_total q r with h|h
  · have hm : below A x t q ≤ below A x t r :=
      slice_cone A (le_refl t) (show q ≤ r + 3/4*(t-t) by simpa using h) x
    exact hm.trans (le_add_of_nonneg_right (by positivity))
  have he := hx.below_bound A t h
  rw [hn,one_pow,mul_one] at he
  rw [abs_of_nonneg (sub_nonneg.mpr h),add_comm]
  exact sub_le_iff_le_add.mp he

theorem compare_speed (hab : a ≤ b) (hs : 0 < s) (hx : OnInterval s x) (hn : ‖x‖ = 1)
    (hD : 0 ≤ D) (hc : Floor A a b (D*s^2)) (V c : ℝ) :
    below A x b (c + (3/4+V)*(b-a)) ≤ below A x a c +
      ((b-a)*D/(Real.pi*s) + |V-D| *(b-a)/(2*Real.pi)) := by
  have ht := slope A hx hn b (c + (3/4+V)*(b-a)) (c + (3/4+D)*(b-a))
  rw [show c + (3/4+V)*(b-a) - (c + (3/4+D)*(b-a)) = (V-D)*(b-a) by ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr hab)] at ht
  rw [← add_assoc]
  exact ht.trans (add_le_add (cone A hab hs hx hn hD hc c) le_rfl)

theorem approximate (hab : a ≤ b) (hs : 0 < s) (hx : OnInterval s x) (hn : ‖x‖ = 1)
    (hD : 0 ≤ D) (hc : Floor A a b (D*s^2)) {y : Kin E} (hy : ‖y‖ ≤ 1) (V c : ℝ) :
    below A y b (c + (3/4+V)*(b-a)) ≤ below A y a c +
      ((b-a)*D/(Real.pi*s) + |V-D| *(b-a)/(2*Real.pi) + 4*‖x-y‖) := by
  have h₁ := (abs_le.mp (below_difference A hn.le hy b (c + (3/4+V)*(b-a)))).1
  have h₂ := (abs_le.mp (below_difference A hn.le hy a c)).2
  linarith only [h₁,h₂,compare_speed A hab hs hx hn hD hc V c]


#print axioms slope
#print axioms compare_speed
#print axioms approximate
end ADM.Gowdy.VolumeFront
