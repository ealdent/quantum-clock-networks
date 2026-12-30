import ModularTime.Margolus

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

variable {x W : ℝ}

theorem jordan (l : 0 ≤ x) (u : x ≤ 2*π) :
    π^2/2*(1-cos x) ≤ x*(2*π-x) := by
  have g := cos_le_one_sub_mul_cos_sq (x := x-π) (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [cos_sub_pi] at g
  have v := pi_pos
  field_simp at g
  linarith

def odd (W : ℝ) := 3*π ≤ W ∧ sin W = 0 ∧ cos W = -1

theorem trig (k : odd W) (a : 0 ≤ x) (b : x ≤ W) :
    W*π/2*(1-cos x)-(W-π)*sin x ≤ x*(W+π-x) := by
  obtain ⟨l,u,v⟩ := k
  have j := pi_gt_three
  have p : 0 < W := by linarith
  have q : 0 ≤ W-π := by linarith
  rcases le_total x (2*π) with h|h
  · linarith [mul_le_mul_of_nonneg_left (margolus a) q,jordan a h]
  have g : W*π/2*(1-cos x) ≤ W*π := by
    linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos x) (mul_pos p pi_pos).le]
  rcases le_total (W-π) x with r|r
  · have s := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr b) (show W-x ≤ π by linarith)
    rw [sin_sub,u,v] at s
    linarith [mul_nonneg q (show 0 ≤ sin x by linarith),
      mul_nonneg (show 0 ≤ x-π by linarith) (sub_nonneg.mpr b)]
  have t : W-π ≤ π*(W-2*π) := by
    nlinarith [mul_nonneg (show 0 ≤ π-1 by linarith) (show 0 ≤ W-3*π by linarith)]
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr r),
    mul_le_mul_of_nonneg_left (neg_one_le_sin x) q]

theorem polynomial (k : odd W) (a : 0 ≤ x) (b : x ≤ W) :
    (W+π-2*x)^2 ≤ W^2+π^2+2*W*π*cos x+4*(W-π)*sin x := by
  linarith [trig k a b]

end Bandwidth

end ModularTime.Krylov
end
