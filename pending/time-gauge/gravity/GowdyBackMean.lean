import GowdyBackPacket

/-! # Weak spatial integrals and the change of mean geometry

The mean difference at fixed coordinates removes the undetermined additive
constant. It is meaningful even when the operator-valued primitive itself
has a nonzero jump, since that jump is independent of time.
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000
variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℝ A]

abbrev period := 2 * Real.pi

theorem integrate_sum {F : ι → ℝ → ℝ} (h : ∀ i, Continuous (F i)) :
    (∫ x in (0:ℝ)..period, ∑ i, F i x) = ∑ i, ∫ x in (0:ℝ)..period, F i x :=
  intervalIntegral.integral_finset_sum fun i _ => (h i).intervalIntegrable _ _

theorem integrate_double (L : A →ₗ[ℝ] ℝ) (F : ι → ι → ℝ → ℝ) (M : ι → ι → A)
    (hc : ∀ i j, Continuous (F i j)) :
    (∫ x in (0:ℝ)..period, L (∑ i, ∑ j, F i j x • M i j)) =
      L (∑ i, ∑ j, (∫ x in (0:ℝ)..period, F i j x) • M i j) := by
  have c (i j : ι) : Continuous (fun x => F i j x * L (M i j)) :=
    (hc i j).mul continuous_const
  simp only [map_sum,map_smul,smul_eq_mul]
  rw [integrate_sum (F := fun i x => ∑ j, F i j x * L (M i j))
    (fun i => continuous_finset_sum _ fun j _ => c i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integrate_sum (F := fun j x => F i j x * L (M i j)) (c i)]
  simp only [intervalIntegral.integral_mul_const]

namespace Packet
variable (P : Packet ι A)

theorem quad_cont (L : A →ₗ[ℝ] ℝ) {F : Wave → Wave → Field}
    (hc : ∀ f g, ContinuousOn (F f g) halfPlane) :
    ContinuousOn (fun p => L (P.quad F p)) halfPlane := by
  simp only [quad_test]
  exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
    (hc _ _).mul continuousOn_const

theorem rate_cont (L : A →ₗ[ℝ] ℝ) : ContinuousOn (fun p => L (P.rate p)) halfPlane := by
  simp only [rate_eq]
  exact P.quad_cont L Wave.rate_cont

theorem spatial_cont (L : A →ₗ[ℝ] ℝ) : ContinuousOn (fun p => L (P.spatial p)) halfPlane := by
  simp only [spatial_eq]
  exact P.quad_cont L Wave.spatial_cont

theorem jump_integral (L : A →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x in (0:ℝ)..period, L (P.spatial (t,x))) = L (P.gamma (1,period)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => L (P.gamma (t,x)))
    (fun x _ => P.gamma_x L (t,x) ht) ((space_cont (P.spatial_cont L) ht).intervalIntegrable _ _),
    ← map_sub]
  have e := P.gamma_jump ht 0
  rw [zero_add] at e
  rw [e]

def meanChange (t : ℝ) : A :=
  period⁻¹ • (∑ i, ∑ j, (∫ x in (0:ℝ)..period,
    (P.u i).mix (P.u j) (t,x) - (P.u i).mix (P.u j) (1,x)) • (P.a i * P.a j))

theorem mean_position (L : A →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    L (P.meanChange t) =
      period⁻¹ * ∫ x in (0:ℝ)..period, L (P.gamma (t,x) - P.gamma (1,x)) := by
  have h (i j : ι) := ((P.u i).mix_smooth (P.u j)).continuousOn
  rw [meanChange,map_smul,smul_eq_mul,← integrate_double L
    (fun i j x => (P.u i).mix (P.u j) (t,x) - (P.u i).mix (P.u j) (1,x))
    (fun i j => P.a i * P.a j) (fun i j =>
      (space_cont (h i j) ht).sub (space_cont (h i j) zero_lt_one))]
  simp only [gamma,quad,sub_smul,Finset.sum_sub_distrib]

theorem mean_rate (L : A →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    L (P.meanChange t) = period⁻¹ *
      ∫ u in (1:ℝ)..t, ∫ x in (0:ℝ)..period, L (P.rate (u,x)) := by
  rw [P.mean_position L ht,← halfPlane_swap (P.rate_cont L) zero_lt_one ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [map_sub]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => L (P.gamma (u,x)))
    (fun u hu => P.gamma_t L (u,x) (time_pos zero_lt_one ht hu))
    (time_integrable (P.rate_cont L) zero_lt_one ht x)).symm

theorem difference_periodic {t : ℝ} (ht : 0 < t) (x : ℝ) :
    P.gamma (t,x+period) - P.gamma (1,x+period) = P.gamma (t,x) - P.gamma (1,x) := by
  have h := (P.gamma_jump ht x).trans (P.gamma_jump zero_lt_one x).symm
  rw [show P.gamma (t,x+period) = _ from (sub_eq_iff_eq_add.mp h)]
  unfold period
  abel

#print axioms jump_integral
#print axioms mean_position
#print axioms mean_rate
#print axioms difference_periodic
end Packet
end ADM.Gowdy.Back
