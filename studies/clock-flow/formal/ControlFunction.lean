import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! A continuous function of a finite unitary preserves every
commutation constraint on that unitary. Use finite spectrum and the
continuous functional calculus, with no generator of motion. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Operator (I : Type*) := Matrix I I ℂ

scoped instance : CStarAlgebra (Operator I) where

variable {U Q : Operator I}

theorem adjoint_commutes (u : U ∈ unitary (Operator I)) (q : Commute U Q) :
    Commute Uᴴ Q := by
  calc
    Uᴴ * Q = Uᴴ * (Q * (U * Uᴴ)) := by rw [show U*Uᴴ=1 from (unitary.mem_iff.mp u).2,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc Q,← q.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show Uᴴ*U=1 from (unitary.mem_iff.mp u).1,Matrix.one_mul]

theorem normal_commutes (a : IsStarNormal U) (q : Commute U Q) (b : Commute Uᴴ Q)
    (f : ℂ → ℂ) : Commute (cfc f U) Q := by
  let Φ := cfcHom (R:=ℂ) a
  have b (p : C(spectrum ℂ U,ℂ)) : Commute (Φ p) Q := by
    induction p using ContinuousMap.induction_on_of_compact with
    | const z =>
      change Commute (Φ (algebraMap ℂ _ z)) Q
      rw [AlgHomClass.commutes Φ]
      exact Algebra.commutes _ _
    | id => simpa only [Φ,cfcHom_id] using q
    | star_id =>
      rw [map_star,cfcHom_id]
      exact b
    | add _ _ x y => rw [map_add]; exact x.add_left y
    | mul _ _ x y => rw [map_mul]; exact x.mul_left y
    | frequently p h =>
      have t : Continuous Φ := cfcHom_continuous a
      have w : IsClosed {p | Commute (Φ p) Q} :=
        isClosed_eq (t.mul continuous_const) (continuous_const.mul t)
      exact w.mem_of_frequently_of_tendsto h Filter.tendsto_id
  rw [cfc_apply f U a (U.finite_spectrum.continuousOn f)]
  exact b _

theorem calculus_commutes (u : U ∈ unitary (Operator I)) (q : Commute U Q)
    (f : ℂ → ℂ) : Commute (cfc f U) Q :=
  normal_commutes (isStarNormal_of_mem_unitary u) q (adjoint_commutes u q) _

end ClockFlow.Conserving
