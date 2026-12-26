import Formal.ClockOffsetFloor

/-!
An eigenvector of the free device energy remains in its
energy sector under every legal propagation. Orthogonality
to the correct initial vector is sufficient for a sharp
preparation error in the very same energy sector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (F : Operator (Device d X))
variable {E : ℝ} (s : Conserving A B F E)
include s

theorem branch_commutes (p : Choice d) (l : Flags) :
    Commute (carry A B p l) F := by
  rcases l with ⟨_|_,_|_,_|_⟩ <;> simp only [carry]
  · exact Commute.one_left _
  · exact Commute.zero_left _
  · exact s.two _
  · exact Commute.zero_left _
  · exact s.one _
  · exact Commute.zero_left _
  · exact (s.two _).mul_left (s.one _)
  exact s.save.mul_left ((s.two _).mul_left (s.one _))

variable (v : Device d X → ℂ) {r : ℝ} (e : Eigen F r v)
include e

theorem sector (p : Choice d) (l : Flags) :
    Eigen F r (carry A B p l v) := by
  rw [Eigen,← commute_apply _ _ (branch_commutes A B F s p l),show F v = _ from e,map_smul]

theorem trial_sector (q : Profile) (z : Policy d) :
    Eigen (liftDevice F) r (trial A B q v z) := by
  funext t
  rcases t with ⟨p,l,k⟩
  change row (liftDevice F _) p l k = ((r:ℂ) • row (trial A B q v z) p l) k
  rw [slice,trial_row,Pi.smul_apply,mode,map_smul,map_smul,
    show F (carry A B p l v) = _ from sector A B F s v e p l,
    smul_comm (q.coeff l:ℂ) (r:ℂ),smul_comm (z p) (r:ℂ)]

end ClockNetwork.Offset
