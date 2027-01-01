import ModularTime.AreaPhaseAngle

/-! One conditional law of low oscillator coordinates. No product or
Gaussian assumption on the residual coordinates or the complex density. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader
open Real MeasureTheory Set
set_option maxHeartbeats 950000

structure Fiber (α : Type*) [MeasurableSpace α] where
  μ : Measure α
  probability : IsProbabilityMeasure μ
  X : ℝ
  Y : α → ℝ
  f : α → ℝ
  g : α → ℂ
  nonneg : 0 ≤ X
  pos : ∀ t, 0 ≤ Y t
  cost : Integrable Y μ
  phase : Measurable f
  density : Measurable g
  bound : ∀ t, ‖g t‖ ≤ 1
  geometry : ∀ t, 4 * (f t)^2 ≤ X * Y t

namespace Fiber
variable {α : Type*} [MeasurableSpace α] (P : Fiber α)
attribute [local instance] probability

def before : ℝ := ‖∫ t, P.g t ∂P.μ‖

def after : ℝ := ‖∫ t, rotate (P.f t)*P.g t ∂P.μ‖

def energy : ℝ := P.X + ∫ t, P.Y t ∂P.μ

theorem energy_nonneg : 0 ≤ P.energy :=
  add_nonneg P.nonneg (integral_nonneg P.pos)

theorem before_mem : P.before ∈ Icc (0:ℝ) 1 :=
  ⟨norm_nonneg _,mean_norm_le_one P.density P.bound⟩

theorem after_mem : P.after ∈ Icc (0:ℝ) 1 := by
  refine ⟨norm_nonneg _, mean_norm_le_one ?_ ?_⟩
  · have hf := P.phase
    have hg := P.density
    unfold rotate
    fun_prop
  · intro t
    rw [norm_mul,rotate_norm,one_mul]
    exact P.bound t

theorem moment : Integrable (fun t => (P.f t)^2) P.μ ∧
    (∫ t, (P.f t)^2 ∂P.μ) ≤ (P.energy/4)^2 := by
  have hi := (P.cost.const_mul P.X).div_const 4
  have hb (t) : (P.f t)^2 ≤ P.X * P.Y t / 4 := by linarith only [P.geometry t]
  have hf : Integrable (fun t => (P.f t)^2) P.μ := by
    apply hi.mono' (P.phase.pow_const 2).aestronglyMeasurable
    filter_upwards with t
    rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hb t
  refine ⟨hf, (integral_mono hf hi hb).trans ?_⟩
  rw [integral_div,integral_const_mul,energy]
  nlinarith only [sq_nonneg (P.X - ∫ t, P.Y t ∂P.μ)]

theorem angular_cost : 4 * (arcsin P.before - arcsin P.after) ≤ P.energy := by
  obtain ⟨h,h'⟩ := P.moment
  have ha := phase_angle P.phase P.density P.bound h
    (div_nonneg P.energy_nonneg (by norm_num : (0:ℝ) ≤ 4)) h'
  unfold before after
  linarith only [ha]

theorem perfect_cost (h : P.after = 0) : 4 * arcsin P.before ≤ P.energy := by
  simpa only [h,arcsin_zero,sub_zero] using P.angular_cost

theorem common_history (h0 : P.before = 1) (h1 : P.after = 0) :
    2*π ≤ P.energy := by
  have h := P.perfect_cost h1
  rw [h0,arcsin_one] at h
  linarith only [h]

end Fiber
end ModularTime.Gowdy.HistoryReader
