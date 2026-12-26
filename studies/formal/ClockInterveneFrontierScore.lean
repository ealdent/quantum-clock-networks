import Formal.ClockInterveneFrontierReadout

/-! One record law works at every false-positive level. Unequal outcomes receive zero, each equal label receives a number in [0,1], and the law includes all trials. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype X] [Fintype Y]

def score (T : Detector X Y) (r : Y → ℝ) : Table X :=
  ∑ i, fun x y => (r i:ℂ) * T.E i x y

omit [Fintype X] in
theorem nonnegative (T : Detector X Y) (r : Y → ℝ) (p : ∀ i, 0 ≤ r i) :
    Positive (score T r) :=
  add_all univ fun i => scale_pos (T.pos i) (p i)

omit [Fintype X] in
theorem admissible (T : Detector X Y) (r : Y → ℝ) (u : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    Binary (score T r) := by
  refine ⟨nonnegative _ _ (fun i => (u i).1),?_⟩
  have t : (diagOne - score T r) = score T (fun i => 1-r i) := by
    funext x y
    simp only [score,Pi.sub_apply,sum_apply,ofReal_sub,ofReal_one,sub_mul,one_mul,
      sum_sub_distrib,Bridge.complete]
  rw [t]
  exact nonnegative _ _ (fun i => sub_nonneg.mpr (u i).2)

theorem expectation (T : Detector X Y) (r : Y → ℝ) (R : Table X) :
    (weight R (score T r)).re = ∑ i, r i * T.output R i := by
  have t : weight R (score T r) = ∑ i, (r i:ℂ) * weight R (T.E i) := by
    simp only [weight,score,sum_apply,mul_sum,mul_left_comm (R _ _)]
    conv_rhs =>
      rw [sum_comm]
      enter [2,x]
      rw [sum_comm]
  rw [t,re_sum]
  simp only [Detector.output,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

variable (G : X → ℝ) (α : ℝ)
def points (p : Duo X) := if p.1 = p.2 then credit G α (G p.1) else 0
def test := score (detector G) (points G α)

theorem physical_test (n : 0 ≤ α) : Binary (test G α) := by
  apply admissible
  intro p
  rw [points]
  split
  · exact ⟨le_min zero_le_one (mul_nonneg (count_pos G (member G _)).le n),min_le_left _ _⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem matching (u v : Duo X) :
    test G α u v = ∑ r, (credit G α (G r):ℂ) * (detector G).E (r,r) u v := by
  simp [test,score,points,Fintype.sum_prod_type,apply_ite,ite_mul]
end Frontier

end ClockNetwork.Intervene.Visibility
