import GowdyHistoryTests
import GowdyHistoryAverage

/-! # The group-averaged form and pointwise solution

The scalar matrix coefficient is absolutely integrable on tests.
Each pointwise orbit integral uses the transported representative.
This avoids evaluating a variable family of L² classes at a fixed
time before choosing representatives. -/
noncomputable section
namespace ADM.Gowdy.History.Dynamics
open MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (D : Dynamics E)

theorem coefficient (x y : Kin E) (a : ℝ) :
    ⟪x,D.W a y⟫_ℂ = ⟪D.frame.symm x,shift a (D.frame.symm y)⟫_ℂ := by
  rw [← D.frame.symm.inner_map_map x (D.W a y),back_W]

theorem group_integrable (x y : tests E) :
    Integrable (fun a : ℝ => ⟪x.val,D.W a y.val⟫_ℂ) := by
  simp_rw [coefficient]
  exact corr_integrable (D.back_integrable x) (D.back_integrable y)

theorem propagated_integrable (x : tests E) (s : ℝ) :
    Integrable (fun r : ℝ => D.U r s (x.val r)) := by
  let T := (D.U 0 s).toLinearIsometry.toContinuousLinearMap
  apply (T.integrable_comp (D.back_integrable x)).congr
  filter_upwards [D.back_ae x.val] with r hr
  change D.U 0 s (D.frame.symm x.val r) = _
  rw [hr,D.comp]

theorem orbit_integrable (x : tests E) (s : ℝ) :
    Integrable (fun a : ℝ => D.U (s-a) s (x.val (s-a))) :=
  (D.propagated_integrable x s).comp_sub_left s

variable [CompleteSpace E]

theorem group_average (x y : tests E) :
    (∫ a : ℝ, ⟪x.val,D.W a y.val⟫_ℂ) = ⟪D.average x,D.average y⟫_ℂ := by
  simp_rw [coefficient]
  exact corr_integral (D.back_integrable x) (D.back_integrable y)

theorem group_average_explicit (x y : Kin E) (hx : Integrable (⇑x)) (hy : Integrable (⇑y)) :
    (∫ a : ℝ, ⟪x,D.W a y⟫_ℂ) =
      ⟪∫ s : ℝ, D.U s 0 (x s), ∫ t : ℝ, D.U t 0 (y t)⟫_ℂ := by
  have he := D.group_average ⟨x,hx⟩ ⟨y,hy⟩
  rw [average_apply,average_apply] at he
  exact he

theorem group_positive (x : tests E) :
    (∫ a : ℝ, ⟪x.val,D.W a x.val⟫_ℂ) = (‖D.average x‖:ℂ)^2 := by
  rw [group_average,inner_self_eq_norm_sq_to_K]
  rfl

theorem group_null (x : tests E) :
    (∫ a : ℝ, ⟪x.val,D.W a x.val⟫_ℂ) = 0 ↔ x ∈ LinearMap.ker D.average := by
  rw [group_average,inner_self_eq_zero,LinearMap.mem_ker]

theorem group_invariant (x y : tests E) (a b : ℝ) :
    (∫ u : ℝ, ⟪(D.act a x).val,D.W u (D.act b y).val⟫_ℂ) =
      ∫ u : ℝ, ⟪x.val,D.W u y.val⟫_ℂ := by
  rw [group_average,group_average,average_act,average_act]

theorem propagated_average (x : tests E) (s : ℝ) :
    (∫ r : ℝ, D.U r s (x.val r)) = D.U 0 s (D.average x) := by
  let T := (D.U 0 s).toLinearIsometry.toContinuousLinearMap
  refine Eq.trans ?_ (T.integral_comp_comm (D.back_integrable x))
  apply integral_congr_ae
  filter_upwards [D.back_ae x.val] with r hr
  change _ = D.U 0 s (D.frame.symm x.val r)
  rw [hr,D.comp]

theorem orbit_average (x : tests E) (s : ℝ) :
    (∫ a : ℝ, D.U (s-a) s (x.val (s-a))) = D.U 0 s (D.average x) :=
  (integral_sub_left_eq_self (fun r => D.U r s (x.val r)) volume s).trans
    (D.propagated_average x s)

theorem average_at_any_slice (x y : tests E) (s : ℝ) :
    (∫ a : ℝ, ⟪x.val,D.W a y.val⟫_ℂ) =
      ⟪∫ a : ℝ, D.U (s-a) s (x.val (s-a)), ∫ b : ℝ, D.U (s-b) s (y.val (s-b))⟫_ℂ := by
  rw [orbit_average,orbit_average,LinearIsometryEquiv.inner_map_map,group_average]

#print axioms group_integrable
#print axioms group_average_explicit
#print axioms group_positive
#print axioms group_null
#print axioms group_invariant
#print axioms orbit_integrable
#print axioms average_at_any_slice
end ADM.Gowdy.History.Dynamics
