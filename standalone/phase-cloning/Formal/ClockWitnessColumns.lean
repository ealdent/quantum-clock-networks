import Formal.ClockWitnessAdditive

/-!
Evaluate the deviation from a chosen energy column by column
in any orthonormal family of clock eigenvectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [DecidableEq K]

variable (A : Family K X) (w : K → Y → ℂ)
variable (F : Operator X) (H : Operator Y) (e : ℝ) (r : K → ℝ)
variable (f : ∀ i, Eigen F (r i) (A.vec i))

omit [Fintype Y] in
theorem on_memory (x : X) : H (fun y => bundle A w (x,y)) =
    expand (fun i => H (w i)) (fun i => A.vec i x) := by
  rw [bundle_line,expand_eq,expand_eq,map_sum]
  exact sum_congr rfl (fun _ _ => map_smul ..)

include f
omit [Fintype Y] in
theorem columns : miss (joined F H) e (bundle A w) =
    bundle A (fun i => miss H (e-r i) (w i)) := by
  funext z
  change F (expand A.vec (fun i => w i z.2)) z.1 +
    H (fun y => bundle A w (z.1,y)) z.2 - e * expand A.vec (fun i => w i z.2) z.1 = _
  rw [apply_expansion _ _ _ _ f,on_memory,bundle]
  simp only [expand,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [miss,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub]
  ring

theorem sum_error :
    error (joined F H) e (bundle A w) = ∑ i, error H (e-r i) (w i) := by
  rw [error,columns A w F H e r f,bundle_mass];rfl

end ClockNetwork.Witness
