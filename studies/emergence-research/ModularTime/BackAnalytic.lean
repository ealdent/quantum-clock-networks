import ModularTime.BackMotion

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Motion
variable [FiniteDimensional ℝ V] [CompleteSpace V] (U : Motion V)

def speed (x : V) := deriv (fun t => U.U t x) 0

theorem velocity (x : V) : HasDerivAt (fun t => U.U t x) (U.speed x) 0 :=
  DifferentiableAt.hasDerivAt (U.all_mem x)

def generator : V →ₗ[ℝ] V where
  toFun := U.speed
  map_add' x y := by
    have h := U.velocity (x+y)
    simp only [map_add] at h
    exact h.unique ((U.velocity x).add (U.velocity y))
  map_smul' a x := by
    have h := U.velocity (a • x)
    simp only [map_smul] at h
    exact h.unique ((U.velocity x).const_smul a)

theorem ode (x : V) (t : ℝ) :
    HasDerivAt (fun s => U.U s x) (U.generator (U.U t x)) t := by
  have h := (U.velocity (U.U t x)).tendsto_slope_zero
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,U.law,add_comm _ t,add_zero] at h
  exact h

/-- Analyticity for every strongly continuous finite-dimensional linear flow. -/
theorem analytic (x : V) : AnalyticLine (fun t => U.U t x) := by
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap U.generator
  have he : (fun t => U.U t x) = Time.reading L x := by
    refine ODE_solution_unique_univ (v:=fun _ z => L z) (s:=fun _ => univ)
      (t₀:=0) (fun _ => L.lipschitz.lipschitzOnWith)
      (fun t => ⟨U.ode x t,mem_univ _⟩) (fun t => ⟨Time.reading_law _ _ t,mem_univ _⟩) ?_
    simp [U.zero,Time.reading,NormedSpace.exp_zero]
  rw [he]
  exact Time.reading_analytic _ _

end Motion

end ModularTime.ReturnTest

