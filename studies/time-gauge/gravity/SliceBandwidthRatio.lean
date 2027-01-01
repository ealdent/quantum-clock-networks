import SliceSampleWindow
import SliceConfidence
import SliceHarmonic

/-! # Matching the log cost to the relative width of a spectral window -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Bandwidth
open Hardy Shift GroupLaw BinaryCell Sample Confidence
open Gowdy.Weyl (fourier)
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
variable {ι : Type*} {l : Filter ι} {A : Space → Space}
  {B d e w : ι → ℝ} {s c a T ε p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} (q : Launch u a j p T ε γ)
theorem compare_log {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/64) :
    Real.log (4/r) ≤ 2 * Real.log (1/(4*r*(1-r))) := by
  have hp : 0 < 1-r := by linarith
  have he : 4/r ≤ (1/(4*r))^2 := by
    field_simp
    linarith
  have h₁ : 1/(4*r) ≤ 1/(4*r*(1-r)) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_right (by positivity) (by linarith))
  have h₂ := Real.log_le_log (by positivity) (he.trans (pow_le_pow_left₀ (by positivity) h₁ 2))
  simpa only [Real.log_pow,Nat.cast_ofNat] using h₂

theorem compare_width {r D b W : ℝ} (hr : 0 < r) (hr' : r ≤ 1/64)
    (hD : 0 < D) (ht : 8*D ≤ T) (hb : 0 < b) (hw : 0 ≤ W)
    (he : Real.log (1/(4*r*(1-r))) / (Real.pi*D*T/(T-4*D)) ≤ W) :
    Real.log (4/r)/(D*b) ≤ (4*Real.pi)*(W/b) := by
  have hs : 0 < T-4*D := by linarith
  have ht' : 0 < T := by linarith
  have hc : Real.pi*D*T/(T-4*D) ≤ 2*Real.pi*D := by
    rw [div_le_iff₀ hs]
    nlinarith only [mul_nonneg (show 0 ≤ Real.pi*D by positivity) (sub_nonneg.mpr ht)]
  have hl := ((div_le_iff₀ (by positivity)).mp he).trans (mul_le_mul_of_nonneg_left hc hw)
  rw [div_le_iff₀ (by positivity),show 4*Real.pi * (W/b) * (D*b) =
    2*(W*(2*Real.pi*D)) by field_simp; ring]
  exact (compare_log hr hr').trans (by linarith only [hl])
#print axioms compare_log
#print axioms compare_width

end Bandwidth

end ADM.Slice
