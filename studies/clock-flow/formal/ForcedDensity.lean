import ClockFlow.WeakLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A complete distributional conclusion. Evaluate the interior
expectation on any continuous observable, using an actual integral. -/
noncomputable section
namespace ClockFlow.Interval
open Real MeasureTheory
variable {s a b : ℝ}

def shape (s a : ℝ) := partner s (optimalCenter s a)
def density (s a x : ℝ) := densityFactor s a / (shape s a x)^2

theorem shape_eq (s a x : ℝ) :
    shape s a x = a*cosh (s*x)+(1-a)*cosh (s*(1-x))/cosh s := by
  simp [shape,partner,optimalCenter,ch,sh,show s*(1-x)=s-s*x by ring,cosh_sub]
  have c := cosh_pos s
  field_simp
  ring

theorem shape_pos (a0 : 0 < a) (a1 : a ≤ 1) (s x : ℝ) : 0 < shape s a x := by
  rw [shape_eq]
  exact add_pos_of_pos_of_nonneg (mul_pos a0 (cosh_pos _))
    (div_nonneg (mul_nonneg (sub_nonneg.mpr a1) (cosh_pos _).le) (cosh_pos _).le)

def primitive (f : Field) : Field :=
  ⟨fun y => ∫ x in (0:ℝ)..y, f x,
    intervalIntegral.continuous_primitive (fun x y => f.continuous.intervalIntegrable x y) 0⟩

theorem primitive_jet (f : Field) : Jet (primitive f) f := by
  intro x
  exact intervalIntegral.integral_hasDerivAt_right (f.continuous.intervalIntegrable 0 x)
    f.continuous.stronglyMeasurable.stronglyMeasurableAtFilter f.continuous.continuousAt

namespace Reading
variable (L : Reading a b)

include L in
theorem left_lt_one : a < 1 := by
  have m := L.pos 1 (fun _ _ => zero_le_one)
  rw [L.mass] at m
  linarith [L.right]

theorem forced (hs : 0 < s) (p : L.Gap s) (sat : shortfall s a b = 0) (f : Field) :
    L.ν f = ∫ x in (0:ℝ)..1, density s a x * f x := by
  have pos (x : ℝ) := shape_pos L.left L.left_lt_one.le s x
  let g : Field := ⟨fun x => f x/(shape s a x)^2,
    f.continuous.div ((shape s a).continuous.pow 2) (fun x => pow_ne_zero _ (pos x).ne')⟩
  have cancel : shape s a * shape s a * g = f := by
    ext x
    change shape s a x * shape s a x * (f x/(shape s a x)^2) = f x
    rw [← sq,mul_div_cancel₀ _ (sq_pos_of_pos (pos x)).ne']
  have h := L.weak_law hs p sat (primitive_jet g)
  change L.ν (shape s a * shape s a * g) =
    densityFactor s a * ((∫ x in (0:ℝ)..1, g x)-(∫ x in (0:ℝ)..0, g x)) at h
  rw [cancel,intervalIntegral.integral_same,sub_zero,← intervalIntegral.integral_const_mul] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro x _
  change densityFactor s a * (f x/(shape s a x)^2) = density s a x * f x
  rw [density]
  ring

end Reading
end ClockFlow.Interval
