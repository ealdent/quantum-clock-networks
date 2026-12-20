import Formal.ClockExchangeLimitReturn

/-!
For positive matrices a zero trace overlap is exactly a zero matrix product. Common calibrated translations preserve this relation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}


theorem orthogonal (h : A.PosSemidef) (q : B.PosSemidef) :
    (A*B).trace.re = 0 ↔ A*B = 0 := by
  refine ⟨fun e => ?_,fun e => by rw [e,Matrix.trace_zero,Complex.zero_re]⟩
  obtain ⟨u,rfl⟩ := ProgramPacking.rays h
  obtain ⟨v,rfl⟩ := ProgramPacking.rays q
  simp only [sum_mul,mul_sum,Matrix.trace_sum,trace_product,Complex.re_sum,
    Complex.ofReal_re] at e ⊢
  have s := (sum_eq_zero_iff_of_nonneg (fun _ _ =>
    sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp e
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => BinaryStates.orthogonal ?_
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Complex.normSq_nonneg _)).mp (s i hi) j hj)

theorem reverse (h : A.IsHermitian) (q : B.IsHermitian) (u : A*B = 0) : B*A = 0 := by
  have e := congrArg Matrix.conjTranspose u
  rwa [Matrix.conjTranspose_mul,h.eq,q.eq,Matrix.conjTranspose_zero] at e

omit [Fintype Z] in
theorem compose (F : Z → ℝ) (ρ : Mat Z) (s t : ℝ) :
    shifted F (shifted F ρ s) t = shifted F ρ (s+t) := by
  ext i j : 1
  simp only [ExchangeRead.entry,ExchangeRead.angle,mul_add,ToneRead.add]
  ring

omit [Fintype Z] in
theorem zero (F : Z → ℝ) (ρ : Mat Z) : shifted F ρ 0 = ρ := by
  ext i j : 1
  simp [ExchangeRead.entry,ExchangeRead.angle,spin,rotation]

theorem common (F : Z → ℝ) (t : ℝ) (g : A*B = 0) :
    shifted F A t * shifted F B t = 0 := by
  ext i j : 1
  have c := congrArg (fun M : Mat Z => M i j) g
  simp only [Matrix.mul_apply,Matrix.zero_apply] at c ⊢
  rw [← mul_zero (spin (angle F t i j)),← c,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have l : angle F t i j = angle F t i x + angle F t x j := by
    unfold ExchangeRead.angle
    ring
  rw [ExchangeRead.entry,ExchangeRead.entry,l,ToneRead.add]
  ring

end ClockNetwork.ExchangeLimit
