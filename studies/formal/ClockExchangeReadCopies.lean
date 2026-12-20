import Formal.ClockQuadratureCriterion
import Formal.ClockMixedReferenceProduct

/-!
Keep two independent preparations at the same unknown
origin. One receives the signed offset. The joint input
is a normalized positive tensor product.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

open scoped ComplexOrder MatrixOrder

def phase (F : Z → ℝ) (s : ℝ) (i : Z) := ToneRead.spin (F i*s)
def shifted (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) := rotate (phase F s) ρ
def twins (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) (f : Bool) :=
  shifted F ρ t ⊗ₖ shifted F ρ (t + ToneRead.signed f s)

theorem rotate_state (h : State ρ) {d : Z → ℂ} (p : UnitPhases d) :
    State (rotate d ρ) := by
  constructor
  · have a := h.positive.mul_mul_conjTranspose_same (Matrix.diagonal d)
    have b : rotate d ρ =
        Matrix.diagonal d * ρ * (Matrix.diagonal d).conjTranspose := by
      ext i j
      rw [Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
      rfl
    rw [b];exact a
  rw [← h.normalized,Matrix.trace,Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.diag_apply,rotate,mul_right_comm,unit_cancel p,one_mul]

theorem tensor_state (h : State ρ) (g : State σ) : State (ρ ⊗ₖ σ) := by
  constructor
  · obtain ⟨u,e⟩ := ProgramPacking.rays h.positive
    obtain ⟨v,d⟩ := ProgramPacking.rays g.positive
    rw [e,d,MixedReference.tensor_left]
    apply Matrix.nonneg_iff_posSemidef.mp
    refine sum_nonneg fun i _ => ?_
    rw [MixedReference.tensor_right]
    exact sum_nonneg fun j _ => by rw [MixedReference.tensor_ray];exact (ray_psd _).nonneg
  rw [Matrix.trace_kronecker,h.normalized,g.normalized,one_mul]

theorem prepared (h : State ρ) (F : Z → ℝ) (t s : ℝ) (f : Bool) :
    State (twins F ρ t s f) :=
  tensor_state (rotate_state h fun _ => ToneRead.unit _) (rotate_state h fun _ => ToneRead.unit _)

end ClockNetwork.ExchangeRead
