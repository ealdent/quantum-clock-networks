import ClockFlow.EdgeCase

/-! Sharp exponent. At every indicated scale r, even a perfect
unit shift and the correct displacement of the origin at a cannot
improve the r² rate in general under the energy requirement. -/
noncomputable section
namespace ClockFlow.Golden.Waves
open Finset
variable {a x y u v h k t : ℝ} {N : ℕ} {i j m n : ℤ}

theorem lower_example (g : Ratio a) (s : 2 ≤ N) {r : ℝ} (v : 0 ≤ r)
    (p : (N:ℝ)*r^2 = 1) :
    ∃ f, Calibration.Rate f ∧ Calibration.Pass f 1 ∧ f 1 = 1 ∧ f a = a ∧
      Nonempty (Lifts f a r) ∧ ∃ x, Band a x ∧ r^2/160 ≤ f x-x := by
  let t : ℝ := 1/(40*(N:ℝ)^2)
  have b : Scale N t := actual s
  have h : clock a N t 1 = 1 := by simpa [clock_zero g b] using clock_step g b 0
  have l : N*t = r^2/40 := by
    apply mul_left_cancel₀ (by positivity : (40:ℝ)*N ≠ 0)
    linarith [b.exactSize]
  refine ⟨clock a N t,clock_rate g b,?_,h,at_shift g b,fit g b v p,N*t/2,?_,?_⟩
  · intro x
    rw [h,clock_step g b]
  · exact ⟨by rw [l]; positivity,by linarith [b.radius,g.pos]⟩
  · linarith [peak g b]

theorem examples (g : Ratio a) (N : ℕ) (s : 2 ≤ N) :
    ∃ (r : ℝ) (f : ℝ → ℝ), 0 < r ∧ (N:ℝ)*r^2 = 1 ∧
      Calibration.Rate f ∧ Calibration.Pass f 1 ∧ f 1 = 1 ∧ f a = a ∧
      Nonempty (Lifts f a r) ∧ ∃ x, Band a x ∧ r^2/160 ≤ f x-x := by
  let r := (Real.sqrt (N:ℝ))⁻¹
  have pr : 0 < r := by unfold r; positivity
  have eq : N*r^2 = 1 := by
    rw [show r = (Real.sqrt (N:ℝ))⁻¹ from rfl,inv_pow,Real.sq_sqrt (by positivity),
      mul_inv_cancel₀ (by positivity)]
  obtain ⟨f,h⟩ := lower_example g s pr.le eq
  exact ⟨r,f,pr,eq,h⟩

end ClockFlow.Golden.Waves
