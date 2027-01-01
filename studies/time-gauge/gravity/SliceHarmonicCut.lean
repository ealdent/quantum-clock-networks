import SliceHarmonicDamp
import SliceHarmonicWeightBase

/-! # Four boundary zeros for the two time bands -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence.Harmonic
open Complex
variable {a b L E C τ : ℝ} {z : ℂ} {F : ℂ → ℂ}

def ends (τ a : ℝ) (z : ℂ) := damp τ (z+a*I) * damp τ (z-a*I)
def cut (τ a b : ℝ) (z : ℂ) := ends τ a z * ends τ b z

theorem ends_diff (a : ℝ) (h : 0 < τ) (hz : 0 ≤ z.re) :
    DifferentiableAt ℂ (ends τ a) z :=
  ((damp_diff h (by rwa [plus_re] : 0 ≤ (z+a*I).re)).comp z
    (differentiableAt_id.add_const _)).mul
    ((damp_diff h (by rwa [minus_re] : 0 ≤ (z-a*I).re)).comp z
      (differentiableAt_id.sub_const _))

theorem cut_diff (a b : ℝ) (h : 0 < τ) (hz : 0 ≤ z.re) :
    DifferentiableAt ℂ (cut τ a b) z :=
  (ends_diff a h hz).mul (ends_diff b h hz)

theorem ends_norm (a : ℝ) (h : 0 < τ) (hz : 0 ≤ z.re) : ‖ends τ a z‖ ≤ 1 := by
  rw [ends,norm_mul]
  exact mul_le_one₀ (damp_norm h (by rwa [plus_re])) (norm_nonneg _)
    (damp_norm h (by rwa [minus_re]))

theorem cut_norm (a b : ℝ) (h : 0 < τ) (hz : 0 ≤ z.re) : ‖cut τ a b z‖ ≤ 1 := by
  rw [cut,norm_mul]
  exact mul_le_one₀ (ends_norm a h hz) (norm_nonneg _) (ends_norm b h hz)

theorem cut_zero (τ : ℝ) (hz : ¬ Regular a b z) : cut τ a b z = 0 := by
  unfold Regular at hz
  push Not at hz
  by_cases h₁ : z + a*I = 0
  · simp [cut,ends,h₁,damp]
  by_cases h₂ : z - a*I = 0
  · simp [cut,ends,h₂,damp]
  by_cases h₃ : z + b*I = 0
  · simp [cut,ends,h₃,damp]
  simp [cut,ends,hz h₁ h₂ h₃,damp]

theorem cut_limit (hz : Regular a b z) :
    Tendsto (fun τ : ℝ => cut τ a b z) (𝓝[>] 0) (𝓝 1) := by
  rcases hz with ⟨h₁,h₂,h₃,h₄⟩
  simpa only [one_mul] using ((damp_limit h₁).mul (damp_limit h₂)).mul
    ((damp_limit h₃).mul (damp_limit h₄))

#print axioms ends_diff
#print axioms cut_diff
#print axioms ends_norm
#print axioms cut_norm
#print axioms cut_zero
#print axioms cut_limit

end Confidence.Harmonic

end ADM.Slice
