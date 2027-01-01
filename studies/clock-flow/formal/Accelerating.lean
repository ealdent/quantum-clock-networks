import ClockFlow.TimeWindow
import ClockFlow.ProperTime

/-! Two strips of matched rest width. Both center lines have
unit proper-time speed; just one of the two sees a horizon. -/
noncomputable section
namespace ClockFlow.Lab
open Set Wedge Rays Tube
variable {A : Type*} [Monoid A] {M : ℝ → ℝ → Set A}
  {S : Set A} {a b c d x y u v l : ℝ}

open Real

def runX (t : ℝ) := exp t/2
def runY (t : ℝ) := -3*exp (-t)/2
def endX (t : ℝ) := 3*exp t/2
def endY (t : ℝ) := -exp (-t)/2

theorem unit_speed (s : ℝ) :
    HasDerivAt (fun t : ℝ => t) 1 s ∧ duration 1 1=1 ∧
    HasDerivAt exp (exp s) s ∧ HasDerivAt (fun t => -exp (-t)) (exp (-s)) s ∧
    duration (exp s) (exp (-s))=1 := by
  refine ⟨hasDerivAt_id' s,by simp [duration],hasDerivAt_exp s,?_,?_⟩
  · simpa using ((hasDerivAt_id' s).neg.exp.neg)
  rw [duration,← exp_add,add_neg_cancel,exp_zero,sqrt_one]

theorem straight : Track (fun t => t-1/2) (fun t => t-1/2)
    (fun t => t+1/2) (fun t => t+1/2) := by
  refine ⟨⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop,
    fun t => by linarith,fun t => by linarith,?_,?_,?_,?_⟩,?_⟩
  all_goals try intro x y p; dsimp; linarith
  exact fun x => ⟨max x 0,le_max_right _ _,by linarith [le_max_left x (0:ℝ)]⟩

theorem accelerating : Track runX runY endX endY := by
  unfold runX runY endX endY
  refine ⟨⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop,
    fun t => by linarith [exp_pos t],fun t => by linarith [exp_pos (-t)],?_,?_,?_,?_⟩,?_⟩
  all_goals try intro x y p; dsimp; linarith [exp_le_exp.mpr p,exp_le_exp.mpr (neg_le_neg p)]
  intro x
  exact ⟨max x 0,le_max_right _ _,by linarith [le_max_left x (0:ℝ),le_max_right x (0:ℝ),add_one_le_exp (max x 0)]⟩

theorem boundary : (∀ s, 0 ≤ s → endY s ≤ 0) ∧
    ∀ y, y < 0 → ∃ s, 0 ≤ s ∧ y ≤ endY s := by
  refine ⟨fun s _ => by unfold endY; linarith [exp_pos (-s)],?_⟩
  intro y hy
  let s := 1/(-y)
  refine ⟨s,(one_div_pos.mpr (neg_pos.mpr hy)).le,?_⟩
  rw [endY,exp_neg,le_div_iff₀ (by norm_num),le_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have p : s*(-y)=1 := one_div_mul_cancel (by linarith)
  nlinarith [add_one_le_exp s]

end ClockFlow.Lab
