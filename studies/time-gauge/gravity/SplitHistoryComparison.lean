import SplitHistoryErase
import SplitHistoryWindow

/-! # A relative-time comparison with nonvanishing advantage and no postselection -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {U : ℝ → Slice.Pair.Op H}

namespace Device
variable (D : Device A) {x y : H}

variable {F : TimeFrame D.E} (W : ThinFrame F)

/-- Guess zero after a yes and s after a no. No label is discarded. -/
def success (s : ℝ) (x : H) (v : Fin F.n → H) : ℝ :=
  ∑ a, (D.yes W 0 x v a + (W.p a / 2 - D.yes W s x v a))

theorem no_label (hs : A.toLinearMap.IsSymmetric) (hu : Dynamics A U)
    (s : ℝ) (x y : H) : D.success W s x (fun _ => y) = 1/2 := by
  rw [success,sum_add_distrib,sum_sub_distrib,D.blind W hs hu,D.blind W hs hu,
    ←sum_div,W.total]
  ring

theorem score (hs : A.toLinearMap.IsSymmetric) (hu : Dynamics A U)
    (s : ℝ) {x : H} (hx : ‖x‖ = 1) :
    D.success W s x (fun a => U (F.time a) x) = 1 - ‖⟪x,U s x⟫_ℂ‖^2 / 2 := by
  rw [success,sum_add_distrib,sum_sub_distrib,D.with_label W hs hu,D.with_label W hs hu,
    ←sum_div,W.total,hu.law.zero,ContinuousLinearMap.one_apply,inner_self_eq_norm_sq_to_K,
    hx,RCLike.ofReal_one,one_pow,norm_one]
  ring

end Device

open Moment (CellPoly speed variance)
open Finite (Space embed generator U normalCut realizes)
variable {f : R} {x : Space} (D : ∀ j, ClockAt f j)

variable {F : ∀ j, TimeFrame (D j).E} (W : ∀ j, ThinFrame (F j))

/-- The observer knows a but not which of the paired times occurred.
The test chosen from a is the same on both branches. -/
theorem comparison (hx : ‖x‖ = 1) (t : ℝ) :
    Tendsto (fun j => (D j).success (W j) (t / speed j) x
      (fun a => Finite.U f 0 j ((F j).time a) x)) atTop (𝓝 (1 - Real.exp (-variance f * t^2) / 2)) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((Finite.fock_survival f 0 (tendsto_const_nhds (x:=t)) hx).div_const 2)
  exact ht.congr' (Eventually.of_forall fun j =>
    ((D j).score (W j) (cut_symmetric f j) (cut_dynamics f j) (t / speed j) hx).symm)

theorem advantage (hf : f ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    1/2 < 1 - Real.exp (-variance f * t^2) / 2 ∧
      1 - Real.exp (-variance f * t^2) / 2 < 1 := by
  have h := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (Moment.variance_pos hf)) (sq_pos_of_ne_zero ht))
  exact ⟨by linarith,sub_lt_self _ (half_pos (Real.exp_pos _))⟩

#print axioms Device.success
#print axioms Device.no_label
#print axioms Device.score
#print axioms comparison
#print axioms advantage

end ADM.Split.Clock
