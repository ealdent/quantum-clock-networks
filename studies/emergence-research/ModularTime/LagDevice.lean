import ModularTime.ScoreGap

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace


/-- Rotating frame. U t acts on the vector between the first
and second test and has phase exp(+itE) at relative energy E. -/
structure Device (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  g : H
  unit : ‖g‖ = 1
  P : H →L[ℂ] H
  proj : ∀ x, P (P x) = P x
  sym : ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ
  U : ℝ → H ≃ₗᵢ[ℂ] H
  law : ∀ t s x, U t (U s x) = U (t+s) x
  origin : ∀ x, U 0 x = x
  steady : ∀ t, U t g = g
  path : ∀ x, Continuous (fun t => U t x)

def target (t : ℝ) := (1+cos (π*t))/2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure ℝ} [IsFiniteMeasure μ]

namespace Device
variable (A : Device H)

def v := A.P A.g
def p := ‖A.v‖^2
def leg (b : Bool) (x : H) := if b then A.P x else x-A.P x
def joint (t : ℝ) (b c : Bool) := ‖A.leg c (A.U t (A.leg b A.g))‖^2
def diff (t : ℝ) := A.joint t true false + A.joint t false true
def reward (t : ℝ) :=
  (1-target t)^2 * A.joint t true true -
    target t*(1-target t)*A.joint t true false + target t * A.joint t false true

def residual (t : ℝ) := A.P (A.U t A.v) - (target t : ℂ) • A.v

/-- Scalar spectral representation of the centered vector. All zero-frequency
weight in excess of p^2 remains in μ. No other spectral regularity is assumed. -/
structure Spectral (μ : Measure ℝ) : Prop where
  re : ∀ t, (⟪A.v,A.U t A.v⟫_ℂ).re = even μ A.p t
  im : ∀ t, (⟪A.v,A.U t A.v⟫_ℂ).im = odd μ t

theorem same : A.P A.v = A.v := A.proj _
theorem idemp (x : H) : (⟪x,A.P x⟫_ℂ).re = ‖A.P x‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),A.sym,A.proj,RCLike.re_to_complex]

theorem plus (t : ℝ) : A.joint t true true = ‖A.P (A.U t A.v)‖^2 := rfl

theorem minus (t : ℝ) : A.joint t true false = A.p - A.joint t true true := by
  change ‖(A.U t A.v) - A.P (A.U t A.v)‖^2 = _
  rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex,A.idemp,LinearIsometryEquiv.norm_map,A.plus,p]
  ring

theorem cross (t : ℝ) : ⟪A.v,A.P (A.U t A.v)⟫_ℂ = ⟪A.v,A.U t A.v⟫_ℂ := by
  rw [← A.sym,A.same]

theorem difference (t : ℝ) : A.diff t = 2*A.p - 2*(⟪A.v,A.U t A.v⟫_ℂ).re := by
  have k : A.joint t false true = ‖A.v - A.P (A.U t A.v)‖^2 := by
    change ‖A.P (A.U t (A.g - A.v))‖^2 = _
    rw [map_sub,A.steady,map_sub]
    rfl
  rw [diff,k,A.minus,norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex,A.cross,A.plus,p]
  ring

end Device


end ModularTime.SpectrumTest

