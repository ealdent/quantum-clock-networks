import ModularTime.AreaGridUniform

/-! The excess in squared price controls the mean imbalance, the
pointwise geometric slack, the winding loss and the grid discrepancy. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Filter Set
set_option maxHeartbeats 1250000

variable {α : Type*} [MeasurableSpace α] (P : Fiber α)
attribute [local instance] Fiber.probability

def loss (x : α) := P.X*P.Y x/4-P.f x^2

def winding (t : ℝ) := t^2-arcSquare t

theorem loss_nonneg (x : α) : 0 ≤ loss P x := by
  unfold loss
  linarith only [P.geometry x]

theorem loss_int : Integrable (loss P) P.μ :=
  ((P.cost.const_mul P.X).div_const 4).sub P.moment.1

theorem split_price :
    (P.energy/4)^2 =
      ((P.X-P.energy/2)/2)^2 + (∫ x, loss P x ∂P.μ) + (∫ x, P.f x^2 ∂P.μ) := by
  unfold loss Fiber.energy
  rw [integral_sub ((P.cost.const_mul P.X).div_const 4) P.moment.1,integral_div,
    integral_const_mul]
  ring

theorem four_losses {n : ℕ} (hz : Cancels (n+1) P.μ P.f) :
    ((P.X-P.energy/2)/2)^2 + (∫ x, loss P x ∂P.μ) + (∫ x, winding (P.f x) ∂P.μ) +
      second n 1 * (∫ x, miss (n+1) (P.f x) ∂P.μ) ≤
      (P.energy/4)^2 - variance (n+1) := by
  unfold winding
  rw [integral_sub P.moment.1 (arc_int P.phase),split_price]
  linarith only [stability P.phase hz]

theorem geometric_rigidity {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (hz : Cancels m P.μ P.f) (he : P.energy ≤ 4*√(variance m)) :
    P.X = 2*√(variance m) ∧ ∀ᵐ x ∂P.μ, P.X * P.Y x = 4 * P.f x^2 := by
  have hc := le_antisymm he (conditional_price P hz)
  have hs := split_price P
  have ha : (P.energy/4)^2 = variance m := by
    rw [hc,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),sq_sqrt (variance_pos hm).le]
  rw [ha] at hs
  have hl := second_moment P.phase P.moment.1 hz
  have hn : 0 ≤ ∫ x, loss P x ∂P.μ := integral_nonneg (loss_nonneg P)
  have hb : (P.X-P.energy/2)/2 = 0 := by nlinarith only [hs,hl,hn]
  have hd : (∫ x, loss P x ∂P.μ) = 0 := by rw [hb] at hs; linarith only [hs,hl,hn]
  refine ⟨by linarith only [hc,hb],?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg (loss_nonneg P) (loss_int P)).mp hd]
    with x hx
  change P.X*P.Y x/4-P.f x^2 = 0 at hx
  linarith only [hx]

end ModularTime.Gowdy.HistoryReader.Grid
