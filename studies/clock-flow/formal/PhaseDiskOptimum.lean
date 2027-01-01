import ClockFlow.PhaseDiskMean
import ClockFlow.PhaseDiskClock

/-! Sharp quantitative separation from every classical common-label model, and a certified numerical interval for two settings. -/
noncomputable section
namespace ClockFlow.PhaseDisk
open Matrix Finset Conserving
open Order (archive)
open Tag (complete weight)
open Answer (dot dot_symm dot_scale dot_sum Symmetry)
open Recall (mass dot_max add_score scale_score)
open PhaseLaw (mixture reject)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D G : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype D] [Fintype G] {R A B X Y U V : Operator I}
  {K T : L → Operator I} {z : ℂ} {W : D → Operator I} {a : D → ℂ}
  {F : G → Operator I} {Z : G → D → ℂ}

variable {B₁ B₂ : G → L → Operator I}

omit [DecidableEq L] in
theorem lower [Nonempty G] (f : directions F R) (r : GroundRelation.density R)
    (s : ∀ i, Commute (F i) R) (b : ∀ i, complete (B₁ i)) (c : ∀ i, complete (B₂ i))
    {e : G → ℝ} (h : fit F B₁ B₂ R e) :
    Fintype.card G * threshold G ≤ ∑ i, e i ∧ ∃ i, threshold G ≤ e i := by
  have t := (exact f r s b c e).mp h
  exact ⟨mean t,worst t⟩

omit [DecidableEq L] in
theorem attain [Nonempty G] (f : directions F R) (r : GroundRelation.density R)
    (s : ∀ i, Commute (F i) R) (b : ∀ i, complete (B₁ i)) (c : ∀ i, complete (B₂ i)) :
    fit F B₁ B₂ R (fun _ => threshold G) :=
  (exact f r s b c _).mpr (boundary G).le

theorem example_bound : (1464466:ℝ)/10000000<threshold Bool ∧ threshold Bool<1464467/10000000 := by
  have a := Answer.norm_two
  norm_num [threshold]
  constructor <;> nlinarith [show 0<(Real.sqrt 2)⁻¹ by positivity]

end ClockFlow.PhaseDisk
