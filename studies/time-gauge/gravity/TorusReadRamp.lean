import TorusReadBase
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A common signed lower slope and inverse stability on a closed interval -/
noncomputable section
namespace ADM.Quantum.TorusRead
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 950000


def window (s r : ℝ) := Icc (s-r) (s+r)

/-- A curve remains in the prescribed derivative band, including both endpoints. -/
structure Ramp (f : ℝ → ℝ) (s r v : ℝ) : Prop where
  radius : 0 < r
  signal : v ≠ 0
  smooth : Differentiable ℝ f
  close : ∀ u ∈ window s r, |deriv f u - v| < |v| / 2

namespace Ramp
variable {f : ℝ → ℝ} {s r v : ℝ} (h : Ramp f s r v)
include h

theorem center : s ∈ window s r := ⟨(sub_lt_self _ h.radius).le,(lt_add_of_pos_right _ h.radius).le⟩

theorem increasing (hv : 0 < v) : StrictMonoOn f (window s r) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h.smooth.continuous.continuousOn fun u hu => ?_
  have he := h.close u (interior_subset hu)
  rw [abs_of_pos hv,abs_lt] at he
  linarith

theorem decreasing (hv : v < 0) : StrictAntiOn f (window s r) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) h.smooth.continuous.continuousOn fun u hu => ?_
  have he := h.close u (interior_subset hu)
  rw [abs_of_neg hv,abs_lt] at he
  linarith

theorem injective : InjOn f (window s r) := by
  rcases h.signal.lt_or_gt with hv|hv
  · exact (h.decreasing hv).injOn
  · exact (h.increasing hv).injOn

theorem derivative_bound {u : ℝ} (hu : u ∈ window s r) : |v|/2 < |deriv f u| := by
  have he := h.close u hu
  have ha := abs_sub_abs_le_abs_sub v (deriv f u)
  rw [abs_sub_comm] at ha
  linarith

theorem separation (u : ℝ) (hu : u ∈ window s r) (w : ℝ) (hw : w ∈ window s r) :
    |v|/2 * |u-w| ≤ |f u - f w| := by
  have step (a b : ℝ) (ha : a ∈ window s r) (hb : b ∈ window s r) (hab : a < b) :
      |v|/2 * |b-a| ≤ |f b - f a| := by
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f hab h.smooth.continuous.continuousOn
      h.smooth.differentiableOn
    have hm := h.derivative_bound (u:=z) ⟨ha.1.trans hz.1.le,hz.2.le.trans hb.2⟩
    rw [he,abs_div] at hm
    exact (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne'))).mp hm.le
  rcases lt_trichotomy u w with hlt|rfl|hgt
  · rw [abs_sub_comm u w, abs_sub_comm (f u) (f w)]
    exact step u w hu hw hlt
  · simp
  · exact step w u hw hu hgt

end Ramp

#print axioms Ramp.increasing
#print axioms Ramp.decreasing
#print axioms Ramp.separation

end ADM.Quantum.TorusRead
