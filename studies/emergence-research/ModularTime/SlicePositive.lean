import ModularTime.SliceRay
import ModularTime.RivalDirection

namespace ModularTime.Slices
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
open MeasureTheory Orientation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {h t r : ℝ}

theorem mean_turn (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hx : Measurable X) (hr : 0 < r) (p : 2-2*‖spec μ X h‖ ≤ r^2) :
    ‖spec μ X (t+h) - ray (spec μ X h) * spec μ X t‖ ≤ r := by
  let w := ray (spec μ X h)
  have wu : ‖w‖ = 1 := unit _
  let f := fun s x => phase (s * X x)
  have b (s : ℝ) : Integrable (f s) μ := spec_ok μ hx s
  have av (s : ℝ) : (∫ x, f s x ∂μ) = spec μ X s := rfl
  have point (x : Ω) : 2*r * ‖f (t+h) x-w*f t x‖ ≤
      2+r^2 - 2*(f h x * conj w).re := by
    have q : f (t+h) x-w*f t x = (f h x-w)*f t x := by
      rw [sub_mul]
      unfold f
      rw [add_mul,add_comm,phase_add]
    have e : ‖f h x-w‖^2 = 2-2*(f h x * conj w).re := by
      rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,wu,
        show ‖f h x‖ = 1 from modulus _]
      ring
    rw [q,norm_mul,show ‖f t x‖ = 1 from modulus _,mul_one]
    nlinarith [sq_nonneg (‖f h x-w‖-r)]
  have i := (b (t+h)).sub ((b t).const_mul w)
  have j := (b h).mul_const (conj w)
  have e := integral_mono (i.norm.const_mul (2*r))
    ((integrable_const (2+r^2)).sub (j.re.const_mul 2)) point
  have g : (spec μ X h * conj w).re = ‖spec μ X h‖ := by
    have l := congrArg (fun z => z * conj w) (polar (spec μ X h))
    change (↑‖spec μ X h‖ : ℂ) * w * conj w = spec μ X h * conj w at l
    rw [← l,mul_assoc,Complex.mul_conj',wu]
    simp
  simp only [Pi.sub_apply] at e
  rw [integral_const_mul,integral_sub (integrable_const _) (j.re.const_mul _),integral_const,
    integral_const_mul,integral_re j,integral_mul_const,av] at e
  simp at g
  simp [RCLike.re_to_complex] at e
  have s := norm_integral_le_integral_norm
    (fun x => f (t+h) x - w*f t x) (μ := μ)
  rw [integral_sub (b _) ((b _).const_mul w),integral_const_mul,av,av] at s
  refine s.trans (le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*r))
  linarith

def rows (μ : Measure Ω) (X : Ω → ℝ) (h : ℝ) (i : ℕ) := spec μ X (i*h)

theorem roll (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hx : Measurable X) (hr : 0 < r) (p : 2-2*‖rows μ X h 1‖ ≤ r^2) (i : ℕ) :
    ‖rows μ X h (i+1) - ray (rows μ X h 1) * rows μ X h i‖ ≤ r := by
  simp only [rows,Nat.cast_one,one_mul] at p
  simpa only [rows,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using
    mean_turn (t := i*h) μ hx hr p
end
end ModularTime.Slices
