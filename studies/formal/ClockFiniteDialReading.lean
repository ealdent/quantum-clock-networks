import Formal.ClockFiniteDialJoint

/-!
On an encoded input the system conditional on a marker label is
exactly the unitary orbit at that label. Any fixed system measurement
can be paired with it, even if that system measurement uses coherence.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {I A : Type} [Fintype A] [Fintype I] {E : I → ℝ} {a : ℝ} (R : Rule E a A) (b : ℝ)
variable {X L : Type} [Fintype X] [Fintype L]

open Stationary Reservoir
open scoped ComplexConjugate
namespace Rule
variable {F K : Operator X} (B : Bands K E)

theorem at_time (u : X → ℂ) (k : A) :
    R.slice b k (mark B u) = flow B a b (R.time k) u := by
  funext x
  simp only [slice,condition,LinearMap.coe_mk,AddHom.coe_mk,dot,vector,flip_time,
    entry,Stationary.flow,LinearMap.sum_apply,LinearMap.smul_apply,sum_apply,Pi.smul_apply,smul_eq_mul]

theorem sample_joint (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K)
    {M : L → Operator X} (h : POVM M) :
    ∃ T : A × L → Operator (X × I), POVM T ∧ (∀ z, Commute (Stationary.joint F K E a) (T z)) ∧
      ∀ e u, Eigen F e u → ∀ k j, mean (T (k,j)) (mark B u) =
        R.prob k * mean (M j) (flow B a b (R.time k) u) := by
  obtain ⟨T,t,g,q⟩ := R.read_both b (herm (E:=E) a f s) h
  refine ⟨T,t,g,fun e u w k j => ?_⟩
  rw [q e _ (Stationary.stationary B a f c w) k j,R.at_time b B]

theorem label_law (s : SymmetricOp K) {M : L → Operator X} (h : POVM M)
    (u : X → ℂ) (k : A) :
    ∑ j, R.prob k * mean (M j) (flow B a b (R.time k) u) = R.prob k * weight u := by
  rw [← mul_sum,← Monitor.mean_sum,h.2,mean,Module.End.one_apply,dot_self,
    Complex.ofReal_re,constant_weight B a b s]

end Rule

end ClockNetwork.FiniteDial
