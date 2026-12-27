import Formal.ClockGroupedPinch

/-!
The correction is the complement of the band compression. It leaves
the free conservation law alone and replaces all excess diagonal
information by the same uniform fallback probability.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Reservoir Selection Witness
variable {K : Operator X} {E : I → ℝ} (P : Bands K E)
variable (m : ℕ) (t : ℝ) (M : Operator X)
def adjusted :=
  (share t m:ℂ) • M + (dust t m:ℂ) • (1 - pinch P M)

theorem formula (u : X → ℂ) :
    mean (adjusted P m t M) u =
      share t m * mean M u + dust t m * (weight u - mean (pinch P M) u) := by
  simp only [adjusted,mean,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    Module.End.one_apply,dot_add_r,dot_scale_r,dot_sub_r,dot_self,Complex.add_re,
    Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re]

theorem aligned (F : Operator X) (f : SymmetricOp F) (c : Commute F K) (b : Commute F M) :
    Commute F (adjusted P m t M) :=
  (b.smul_right _).add_right (((Commute.one_right F).sub_right
    (alongside P M F f c b)).smul_right _)

variable {m} [NeZero m] (v : t ≤ 1) (Q : ZMod m → Operator X) (p : POVM Q)
include v p
theorem normalized :
    POVM (fun k => adjusted P m t (Q k)) := by
  have g := kept P Q p
  apply assembled
  · intro k u w
    simp only [adjusted,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
      Module.End.one_apply,dot_add_r,Universal.dot_plus,dot_scale_r,dot_sub_r,
      dot_scale_l,dot_sub_l,Complex.conj_ofReal,(p.1 k).herm u w,(g.1 k).herm u w]
  · intro k u
    rw [formula]
    exact add_nonneg (mul_nonneg (share_iv t v).1.le ((p.1 k).lower _))
      (mul_nonneg (dust_nn t v) (sub_nonneg.mpr ((g.1 k).upper _)))
  intro u w
  have b : share t m + dust t m * (m-1:ℝ) = 1 := by
    have h := balance (m:=m) t v
    unfold Reservoir.signal dust at h
    unfold dust
    linarith only [h]
  have j : ∑ k, dot u (pinch P (Q k) w) = dot u w := total_matrix _ g u w
  simp only [adjusted,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    Module.End.one_apply,dot_add_r,dot_scale_r,dot_sub_r,sum_add_distrib,
    ← mul_sum,sum_sub_distrib,total_matrix Q p,j,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul]
  have c := congrArg Complex.ofReal b
  push_cast at c
  linear_combination dot u w * c

end ClockNetwork.Grouped
