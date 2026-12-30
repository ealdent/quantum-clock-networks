import ModularTime.BackRegular
import ModularTime.Generator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Real strong continuity suffices. There is no differentiability assumption. -/
structure Motion (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  U : ℝ → V →L[ℝ] V
  zero : ∀ x, U 0 x = x
  law : ∀ s t x, U s (U t x) = U (s+t) x
  strong : ∀ x, Continuous (fun t => U t x)

namespace Motion
variable (U : Motion V)

def domain : Submodule ℝ V where
  carrier := {x | DifferentiableAt ℝ (fun t => U.U t x) 0}
  add_mem' := by
    intro x y (hx : DifferentiableAt _ _ _) (hy : DifferentiableAt _ _ _)
    change DifferentiableAt ℝ (fun t => U.U t (x+y)) 0
    simp only [map_add]
    exact hx.add hy
  zero_mem' := by
    change DifferentiableAt ℝ (fun t => U.U t 0) 0
    simp
  smul_mem' := by
    intro r x (h : DifferentiableAt _ _ _)
    change DifferentiableAt ℝ (fun t => U.U t (r • x)) 0
    simp only [map_smul]
    exact h.const_smul r

def integral (x : V) (s : ℝ) := ∫ t in (0:ℝ)..s, U.U t x
variable [CompleteSpace V]
theorem ftc (x : V) (s : ℝ) : HasDerivAt (U.integral x) (U.U s x) s :=
  intervalIntegral.integral_hasDerivAt_right ((U.strong x).intervalIntegrable _ _)
    ((U.strong x).stronglyMeasurableAtFilter _ _) (U.strong x).continuousAt

theorem translate (x : V) (h t : ℝ) :
    U.U t (U.integral x h) = U.integral x (t+h) - U.integral x t := by
  unfold integral
  rw [← (U.U t).intervalIntegral_comp_comm ((U.strong x).intervalIntegrable 0 h),
    intervalIntegral.integral_interval_sub_left ((U.strong x).intervalIntegrable _ _)
      ((U.strong x).intervalIntegrable _ _)]
  simp only [U.law]
  simpa only [add_zero] using
    (intervalIntegral.integral_comp_add_left (a:=0) (b:=h) (fun v => U.U v x) t)

theorem integral_mem (x : V) (s : ℝ) : U.integral x s ∈ U.domain := by
  change DifferentiableAt ℝ (fun t => U.U t (U.integral x s)) 0
  simp only [U.translate]
  have h : DifferentiableAt ℝ (fun t => U.integral x (t+s)) 0 :=
    (U.ftc x _).differentiableAt.comp (0:ℝ) (differentiableAt_id.add_const s)
  exact h.sub (U.ftc x _).differentiableAt

theorem all_mem [FiniteDimensional ℝ V] (x : V) : x ∈ U.domain := by
  have lim := (U.ftc x 0).tendsto_slope_zero
  rw [U.zero] at lim
  apply U.domain.closed_of_finiteDimensional.mem_of_tendsto lim
  exact .of_forall (fun t => U.domain.smul_mem _
    (U.domain.sub_mem (U.integral_mem _ _) (U.integral_mem _ _)))

end Motion

end ModularTime.ReturnTest

