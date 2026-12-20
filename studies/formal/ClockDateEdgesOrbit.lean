import Formal.ClockDateEdgesFourier

/-!
These are dates on a single stationary clock. Biasing a matched energy level commutes with the local shift, so the same source supplies every input. No choice of the hidden date enters its amplitudes.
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

def clock (o : Fin d) (u v : ℝ) :=
  let Y := scale (basis d) (level (o,o)) u v
  Y * band d 1 * Y

def orbit (o : Fin d) (u v : ℝ) (i : Fin d) :=
  ExchangeRead.shifted (localClock d) (clock o u v) (DatePrecision.date i)

omit [Fintype Z] in
theorem diag_scale (p : base P = TickLimit.pinned (base P)) (z : Z) (u v : ℝ) :
    ∃ f : Z → ℂ, scale P (level z) u v = Matrix.diagonal f := by
  refine ⟨fun i => (u:ℂ)*base P i i + ((v-u:ℝ):ℂ)*(if i=z then 1 else 0),?_⟩
  unfold scale
  rw [p,level,TickLimit.pinned]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,Matrix.diagonal_apply]
  split <;> simp

theorem orbit_eq (o : Fin d) (u v : ℝ) :
    orbit o u v = list (basis d) (level (o,o)) u v := by
  obtain ⟨f,h⟩ := diag_scale (diagonal (Nat.zero_lt_of_lt o.isLt)) (o,o) u v
  funext i
  change rotate _ _ = _ * rotate _ _ * _
  ext x y : 1
  simp only [clock,h,rotate,localClock,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem stationary (o : Fin d) (u v : ℝ) :
    ExchangeRead.Stationary (BandClock.total d) (clock o u v) := by
  obtain ⟨f,h⟩ := diag_scale (diagonal (Nat.zero_lt_of_lt o.isLt)) (o,o) u v
  intro i j t
  simp only [clock,h,Matrix.diagonal_mul,Matrix.mul_diagonal] at t
  exact BandClock.stationary d 1 _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul t))

theorem normalized (o : Fin d) (a : Amplitudes d u v) : State (clock o u v) := by
  have z : State (orbit o u v o) := by
    rw [orbit_eq]
    exact state (dials o) (by rwa [Fintype.card_fin]) o
  have e : State (ExchangeRead.shifted (localClock d) (orbit o u v o) (-DatePrecision.date o)) :=
    ExchangeRead.rotate_state z (fun _ => ToneRead.unit _)
  rwa [orbit,ExchangeLimit.compose,add_neg_cancel,ExchangeLimit.zero] at e

end ClockNetwork.DateEdges
