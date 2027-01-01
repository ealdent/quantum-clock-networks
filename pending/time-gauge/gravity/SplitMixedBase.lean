import SplitChain
import SplitTransport
import SplitAxialKernel

/-! # The pointwise square rule is necessary for mixed preservation -/
noncomputable section
namespace ADM.Split.MixTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat Transport
open Dispersion (Axial)
open AxialData
variable {n : ℕ} {L B : Stencil n} {a : Cell n → ℝ}

structure Dual (L B : Stencil n) : Prop where
  one : L 1 = 0
  adjoint : ∀ f g, mean n (f * L g) = mean n (B f * g)
  conserve : B 1 = 0

def defect (B : Stencil n) (a : Cell n → ℝ) :=
  (2 : ℝ) • (a * B a) - B (a * a)

theorem centered (h : Dual L B) (a : Cell n → ℝ) (f : R) :
    poisson (generator L) ((normal f).grid n) (data 1 a 0 1) =
      2 * mean n (sample n f * defect B a) :=
  (Transport.derivative h.one h.adjoint (flat_data _ _ _ _) _).unique
    (Chain.normal_deriv h.conserve a f)

theorem edge (h : Dual L B) (a : Cell n → ℝ) (f : R) :
    poisson (generator L) ((Laplace.normalEdge f).grid n) (data 1 a 0 1) =
      2 * mean n (sample n f * defect B a) :=
  (Transport.derivative h.one h.adjoint (flat_data _ _ _ _) _).unique
    (Chain.normalEdge_deriv h.conserve a f)

def lapseFor (B : Stencil n) (a : Cell n → ℝ) := NodeJet.scalar (defect B a) 0

theorem self (B : Stencil n) (a : Cell n → ℝ) :
    2 * mean n (sample n (lapseFor B a) * defect B a) = 0 ↔ defect B a = 0 := by
  have he : sample n (lapseFor B a) = defect B a := funext (NodeJet.scalar_value _ _)
  rw [he,mul_eq_zero,or_iff_right two_ne_zero,AxialLie.mean_self_zero]

theorem idempotent (B : Stencil n) (he : a*a = a) : defect B a = 0 ↔ B a = 0 := by
  rw [defect,he]
  constructor
  · intro hh
    funext x
    have ht := congrFun hh x
    have hx := congrFun he x
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,Pi.mul_apply,smul_eq_mul] at hx ht ⊢
    have hu : a x * (a x - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hu with he|he
    · rw [he] at ht; linarith
    · rw [sub_eq_zero.mp he] at ht; linarith
  · intro h
    rw [h,mul_zero,smul_zero,sub_self]

theorem select (h : Dual L B) (ha : Axial a) (hB : defect B a ≠ 0) :
    OnGrid (data 1 a 0 1) ∧ generator L (data 1 a 0 1) = 0 ∧
      ∃ f : R, poisson (generator L) ((normal f).grid n) (data 1 a 0 1) ≠ 0 ∧
               poisson (generator L) ((Laplace.normalEdge f).grid n) (data 1 a 0 1) ≠ 0 := by
  refine ⟨onGrid one_ne_zero ha (fun _ _ _ => rfl) _,generator_flat h.one (flat_data _ _ _ _),
    lapseFor B a,?_⟩
  rw [centered h,edge h,and_self]
  exact mt (self B a).mp hB

#print axioms centered
#print axioms edge
#print axioms self
#print axioms idempotent
#print axioms select

end ADM.Split.MixTest
