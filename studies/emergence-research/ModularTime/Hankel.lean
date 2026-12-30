import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RealDeriv

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

abbrev line : Measure ℝ := volume.restrict (Ioi 0)

def hankel (f : ℝ → ℂ) : Prop :=
  ∃ F : ℝ → ℂ, ∀ᵐ x ∂line, ∀ᵐ y ∂line, f x * f y = F (x+y)

theorem forward {h : ℝ} (hh : 0 ≤ h) {P : ℝ → Prop}
    (a : ∀ᵐ x ∂line, P x) : ∀ᵐ x ∂line, P (x + h) := by
  rw [ae_restrict_iff' measurableSet_Ioi] at a ⊢
  filter_upwards [(measurePreserving_add_right volume h).quasiMeasurePreserving.ae a] with x m v
  exact m (show (0:ℝ) < x+h from add_pos_of_pos_of_nonneg v hh)

variable {f : ℝ → ℂ}

theorem parallel (p : hankel f) {h : ℝ} (hh : 0 ≤ h) :
    ∀ᵐ x ∂line, ∀ᵐ y ∂line, f x * f (y+h) = f (x+h) * f y := by
  obtain ⟨F,a⟩ := p
  filter_upwards [a,forward hh a] with x u v
  filter_upwards [forward hh u,v] with y l r
  rw [l,r,add_right_comm x h y,add_assoc]

theorem dependent (p : hankel f) (n : ¬ ∀ᵐ x ∂line, f x = 0)
    {h : ℝ} (hh : 0 ≤ h) : ∃ z : ℂ, ∀ᵐ x ∂line, f (x+h) = z * f x := by
  by_contra! e
  apply n
  filter_upwards [parallel p hh] with x g
  by_contra m
  apply e (f (x+h)/f x)
  filter_upwards [g] with y k
  apply mul_left_cancel₀ m
  rw [k,← mul_assoc,mul_div_cancel₀ _ m]

theorem semigroup {c : ℝ → ℂ} (n : ¬ ∀ᵐ x ∂line, f x = 0)
    (g : ∀ h, 0 ≤ h → ∀ᵐ x ∂line, f (x+h) = c h * f x)
    {s t : ℝ} (a : 0 ≤ s) (b : 0 ≤ t) : c (s+t) = c s * c t := by
  by_contra e
  apply n
  filter_upwards [g _ (add_nonneg a b),g _ b,forward b (g _ a)] with x k l m
  by_contra z
  apply e
  apply mul_right_cancel₀ z
  rw [← k,add_comm s t,← add_assoc,m,l,mul_assoc]

end ModularTime.RayModel
end
