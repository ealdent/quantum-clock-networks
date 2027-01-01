import ADMSylvester
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Matrix calculus for the homogeneous Einstein evolution -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

abbrev M := Matrix I I ℝ

/-- Actual time derivatives, checked entry by entry. -/
def Step (q : ℝ → M) (H : M) (t : ℝ) : Prop :=
  ∀ i j : I, HasDerivAt (fun r => q r i j) (H i j) t

namespace Step
variable {q p : ℝ → M} {H D : M} {t : ℝ}

theorem const (A : M) : Step (fun _ => A) 0 t :=
  fun i j => hasDerivAt_const t (A i j)

theorem add (hq : Step q H t) (hp : Step p D t) : Step (fun r => q r + p r) (H + D) t :=
  fun i j => (hq i j).add (hp i j)

theorem sub (hq : Step q H t) (hp : Step p D t) : Step (fun r => q r - p r) (H - D) t :=
  fun i j => (hq i j).sub (hp i j)

theorem smul {f : ℝ → ℝ} {a : ℝ} (hq : Step q H t) (hf : HasDerivAt f a t) :
    Step (fun r => f r • q r) (a • q t + f t • H) t :=
  fun i j => hf.mul (hq i j)

theorem mul (hq : Step q H t) (hp : Step p D t) :
    Step (fun r => q r * p r) (H * p t + q t * D) t := by
  intro i j
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hq i k).mul (hp k j)

theorem trace (hq : Step q H t) :
    HasDerivAt (fun r => (q r).trace) H.trace t :=
  HasDerivAt.fun_sum fun i _ => hq i i

end Step

/-- Spatial metric, reciprocal tensor, contravariant physical momentum,
volume, reciprocal volume and signed lapse. -/
structure Slice where
  q : ℝ → M
  b : ℝ → M
  P : ℝ → M
  v : ℝ → ℝ
  w : ℝ → ℝ
  N : ℝ → ℝ

namespace Slice
variable (m : Slice)

/-- The mixed canonical momentum and mixed expansion tensor. -/
def L (t : ℝ) := m.P t * m.q t
def K (t : ℝ) := m.w t • (m.L t - ((m.L t).trace / 2) • (1:M))
def lowered (t : ℝ) := m.q t * m.K t
def expansion (t : ℝ) := (m.K t).trace
def D (t : ℝ) := m.N t • m.K t
def E (t : ℝ) := (m.N t)⁻¹ • m.lowered t
def a (t : ℝ) := deriv m.N t / m.N t

/-- The homogeneous canonical equations and Hamiltonian constraint.
All derivatives here are in the original time coordinate. -/
structure Canonical (Λ t : ℝ) : Prop where
  symmetric : (m.q t)ᵀ = m.q t
  symP : (m.P t)ᵀ = m.P t
  inv : m.b t * m.q t = 1
  reverse : m.q t * m.b t = 1
  volume : m.v t * m.w t = 1
  sign : m.N t ≠ 0
  diff : DifferentiableAt ℝ m.N t
  energy : m.w t * ((m.L t * m.L t).trace - (m.L t).trace ^ 2 / 2) = -(2*Λ*m.v t)
  metric : Step m.q ((2*m.N t) • m.lowered t) t
  momentum : Step m.P ((-2*m.N t) • (m.K t * m.P t) - (2*m.N t*Λ*m.v t) • m.b t) t
  density : HasDerivAt m.w (-(m.N t * m.expansion t * m.w t)) t

theorem expansion_eq (t : ℝ) : m.expansion t = -(m.w t * (m.L t).trace / 2) := by
  rw [expansion,K,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one]
  norm_num [I]
  ring

theorem commute (t : ℝ) : m.K t * m.L t = m.L t * m.K t := by
  rw [K,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one]

end Slice

#print axioms Step.mul
#print axioms Slice.expansion_eq
#print axioms Slice.commute
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
