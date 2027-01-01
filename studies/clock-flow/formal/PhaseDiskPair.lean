import ClockFlow.PhaseDiskStationary

/-! An explicit saturating two-bit clock comparison with only one classical phase bit and stationary outputs. -/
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

open Shifts Interference
open PhaseLaw (commands Pair through steady)

omit [DecidableEq L] in
theorem model_density (b : complete K) (c : complete T) (r : GroundRelation.density R)
    (w : ∀ d, 0≤W d) (h : ∑ d, W d=R) (z : ∀ d, ‖a d‖=1) :
    GroundRelation.density (PhaseLaw.mixture K T a W) := by
  constructor
  · rw [← nonneg_iff_posSemidef]
    exact sum_nonneg fun d _ =>
      ((nonneg_iff_posSemidef.mp (w d)).mul_mul_conjTranspose_same _).nonneg
  rw [PhaseLaw.mixture,trace_sum,← r.2]
  conv_rhs => rw [← h,trace_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [archive,trace_mul_cycle,Coherence.isometry (PhaseLaw.valid b c (z d)),Matrix.one_mul]

def best := pieces commands (contrast fun _ => threshold Bool) Shifts.mixture

def rival (s : Bool) := PhaseLaw.mixture (reading true) (reading false) (signs Bool s) best

theorem optimal (s : Bool) : GroundRelation.density (rival s) ∧
    Coherence.system (H ())*rival s=0 ∧ dot (rival s) (test s)=threshold Bool := by
  have r := Shifts.mix_density
  have b := (reading_ok true).complete
  have c := (reading_ok false).complete
  have w : ∀ d, 0≤best d := pieces_positive clocks steady r.1.nonneg (boundary Bool).le
  have t : ∑ d, best d=Shifts.mixture := add _ _ _
  refine ⟨model_density b c r w t (signs_ok s),?_,?_⟩
  · rw [rival,PhaseLaw.mixture,Matrix.mul_sum]
    apply sum_eq_zero
    intro d _
    apply Coherence.archive_kernel _ (hidden_kernel steady _ _ mix_constraint)
    exact SourceSign.preserves d
  have e := congrFun (realize clocks r steady (contrast fun _ => threshold Bool)) s
  change bias (commands s) (signs Bool s) best=1-2*threshold Bool at e
  rw [rival,test,rate b c (clocks.1 s) w t r (signs_ok s),e]
  ring

end ClockFlow.PhaseDisk
