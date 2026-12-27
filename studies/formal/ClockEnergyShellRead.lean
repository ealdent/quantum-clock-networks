import Formal.ClockEnergyShellPure

/-!
A diagonal operation d can be a local phase or a sector
filter followed by a phase. The trace is unconditional.
Define the charge leakage separately from any record.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexConjugate
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}
variable {L : X → K} {R : Y → K} {a : X → ℂ} {b : Y → ℂ}
variable {M : Operator (X × Y)} {ρ : Mat (X × Y)}

def rotate (d : Z → ℂ) (σ : Mat Z) : Mat Z :=
  fun i j => d i * σ i j * conj (d j)

def answer (T : Operator Z) (σ : Mat Z) (d : Z → ℂ) :=
  BinaryStates.probability T (rotate d σ)

def localPhase (L : X → K) (φ : K → ℂ) (z : X × Y) := φ (L z.1)

def outsideMass (D : Z → Prop) (σ : Mat Z) :=
  answer (1:Operator Z) σ (part (fun z => ¬D z) 1)

def ensemble (w : I → ℝ) (v : I → Z → ℂ) := ∑ i, w i • ray (v i)

def Separable (ρ : Mat (X × Y)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (a : J → X → ℂ) (b : J → Y → ℂ),
    (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
    (∀ k, weight (a k) = 1) ∧ (∀ k, weight (b k) = 1) ∧
    ρ = ensemble w (fun k => Apparatus.product (a k) (b k))

omit [Fintype Z] in
theorem evolve (d : Z → ℂ) (v : I → Z → ℂ) (w : I → ℝ) :
    rotate d (ensemble w v) = ensemble w (fun i => d * v i) := by
  ext i j
  simp only [rotate,ensemble,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    ray,Matrix.vecMulVec_apply,Pi.star_apply,Pi.mul_apply,star_mul',starRingEnd_apply,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem integrate (T : Operator Z) (d : Z → ℂ) (v : I → Z → ℂ) (w : I → ℝ) :
    answer T (ensemble w v) d = ∑ i, w i * mean T (d * v i) := by
  rw [answer,evolve]
  simp only [BinaryStates.probability,ensemble,Matrix.mul_sum,Matrix.mul_smul,
    Matrix.trace_sum,Matrix.trace_smul,ray_prob,Complex.real_smul,Complex.re_sum,
    Complex.re_ofReal_mul,mean]

theorem spill_sum (D : Z → Prop) (v : I → Z → ℂ) (w : I → ℝ) :
    outsideMass D (ensemble w v) = ∑ i, w i * spill D (v i) := by
  rw [outsideMass,integrate]
  refine sum_congr rfl fun i _ => ?_
  have e : part (fun z => ¬D z) (1:Z → ℂ) * v i = part (fun z => ¬D z) (v i) := by
    funext z
    by_cases a : D z <;> simp [part,a]
  rw [e,mean,Module.End.one_apply,dot_self,Complex.ofReal_re]
  rfl

end ClockNetwork.EnergyShell
