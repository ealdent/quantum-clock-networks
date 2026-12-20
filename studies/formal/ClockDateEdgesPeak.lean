import Formal.ClockDateRiskLimit
import Formal.ClockDatePrecisionExample

/-!
Start with an orthogonal rank-one reading for each date. One distinguished energy level has the same population in each state. This is the only energy level whose weight we will vary relative to the others.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateEdges
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader (base Flat Legal)
open DateRisk (best)
open BandClock (band Site localClock)
variable {d n : ℕ} {x y u v w α β η : ℝ}
variable {D K W J : Mat Z} {F : Z → ℝ}

structure Dials (P : I → Mat Z) (J : Mat Z) : Prop where
  states : ∀ i, State (P i)
  proj : ∀ i, P i * P i = P i
  apart : TickLimit.Apart P
  single : State J
  fixed : J*J = J
  active : base P * J = J
  equal : ∀ i, P i * J * P i = ((Fintype.card I:ℝ)⁻¹) • P i

theorem present (h : Dials P J) (i : I) : base P * P i = P i := by
  rw [base,sum_mul,sum_eq_single i,h.proj]
  · intro j _ g
    exact h.apart j i g
  simp

theorem full (h : Dials P J) : base P * base P = base P := by
  rw [show base P * base P = ∑ i, base P * P i from mul_sum _ _ _]
  simp only [present h]
  rfl

theorem psd (h : Dials P J) : (base P).PosSemidef :=
  DateReader.positive fun i => (h.states i).positive

theorem other (h : Dials P J) : J * base P = J :=
  DateReader.fixes (psd h) h.single h.active

theorem corners (h : Dials P J) (i : I) : P i * base P = P i :=
  DateReader.fixes (psd h) (h.states i) (present h i)

theorem count (h : Dials P J) : (base P).trace = (Fintype.card I : ℂ) := by
  simp [base,Matrix.trace_sum,(h.states _).normalized]

theorem remaining (h : Dials P J) : (base P-J).PosSemidef := by
  have a := DateRisk.form ((psd h).isHermitian.sub h.single.positive.isHermitian)
  rwa [sub_mul,mul_sub,mul_sub,full h,other h,h.active,h.fixed,sub_self,sub_zero] at a

end ClockNetwork.DateEdges
