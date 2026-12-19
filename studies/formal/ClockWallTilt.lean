import Formal.ClockWallUniform

/-!
The visible threshold is sharp even with hidden colors and fair,
independent input qubits. A normalized triangular tilt lowers a remote
joint probability by a finite amount. The inputs remain inside the model.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Intervention
variable {m : ℕ} {i j : ZMod n}

def adjust (i : ZMod n) := (Real.sqrt (totalMass (tilted i true)) : ℂ)⁻¹
def rampState (i : ZMod n) (q : ℕ) :=
  uniformWave (Program.forward (graph n) i) (fair _) q (fun t => adjust i * ramp i t)
def arrival (q : ℕ) (i j : ZMod n) (p : Input n) (x : Space n q Bool) :=
  p i = true ∧ sent x.2 j = some true

omit [NeZero n] [NeZero q] [Fact (2 < n)] in
theorem total_nn {V D : Type} [DecidableEq V] [Fintype V] [Fintype D] {G : SimpleGraph V}
    (u : State G D → ℂ) : 0 ≤ totalMass u := positive _

omit [NeZero q] in
theorem normalized_factor (i : ZMod n) :
    Complex.normSq (adjust i) = (totalMass (tilted i true))⁻¹ := by
  have z : 0 ≤ totalMass (tilted i true) := total_nn _
  rw [adjust,Complex.normSq_inv,Complex.normSq_ofReal,← sq,Real.sq_sqrt z]

omit [NeZero n] [NeZero q] [Fact (2 < n)] in
theorem scaled_hit {V D : Type} [DecidableEq V] [Fintype V] [Fintype D] {G : SimpleGraph V}
    (P : State G D → Prop) (w : State G D → ℂ) (c : ℂ) :
    massAt P (fun a => c * w a) = Complex.normSq c * massAt P w := by
  simp only [massAt,hit,Complex.normSq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by split <;> simp

variable (e : (n:ZMod q) ≠ 0)
include e

theorem ramp_unit (i : ZMod n) (p : n = 2*m) : mass (rampState i q) = 1 := by
  have l : (0:ℝ) < m := by
    have z : 2 < n := Fact.out
    exact_mod_cast (show 0 < m by omega)
  have a := multiplicity_pos n
  rw [rampState,uniform_mass e,weight_scale,normalized_factor,tilted,total_ramp _ p]
  have d : weight (ramp i) = (m:ℝ)*(2*m^2+1)/3 := ring_norm i p
  rw [d]; field_simp

theorem ramp_price (i : ZMod n) (p : n = 2*m) :
    joint (Program.forward (graph n) i) (fair _) (rampState i q) = cost m := by
  have k : grad (fun t => adjust i * ramp i t) = fun t => adjust i * grad (ramp i) t :=
    funext fun _ => (mul_sub ..).symm
  have d : weight (grad (ramp i)) = (n:ℝ) := by
    simp [weight,fun t => ramp_grad i t p,ZMod.card]
  have z : 2 < n := Fact.out
  have l : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have a := multiplicity_pos (2*m)
  rw [rampState,uniform_energy e,k,weight_scale,normalized_factor,tilted,total_ramp _ p,d,cost,p]
  push_cast; field_simp; norm_num

theorem ramp_event (i j : ZMod n) :
    report (rampState i q) (arrival q i j) = observed i j true / 2 := by
  have k : lift (relay (graph n) i true) (fun t => adjust i * ramp i t) =
      fun a => adjust i * tilted i true a := by
    funext a
    unfold tilted lift
    split <;> simp
  unfold arrival
  rw [rampState,observe_relay e,fair_half,k,observed,scaled_hit,normalized_factor,
    div_eq_mul_inv,div_eq_mul_inv]; ring

theorem ramp_loss (ij : i ≠ j) (p : n = 2*m) (d : pos i j = m) :
    1/40 ≤ localRead (fair _) i j true - report (rampState i q) (arrival q i j) := by
  have t := Circle.visible ij p d
  have z : observed i j false = 0 := by
    rw [observed,tilted_count ij p d,if_neg (by decide),zero_div]
  rw [dark_signal ij,z] at t
  rw [ramp_event e,read_law,(internal ij).1]
  linarith

end ClockNetwork.Wall
