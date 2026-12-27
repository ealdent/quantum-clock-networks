import Formal.ClockInterveneVisibleModes

/-! Calibrate phase to a selected gap. This is an energy-diagonal
operation. No time elapsed between deliveries is used as input. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

variable {A B C D L R : Type}

def adjust (t : ℝ) (a : Bool) (x : ℝ) := if a then Pulse.wave (t*x) else 1
def gates (H : L → ℝ) (K : R → ℝ) (t : ℝ) (a b : Bool) (x : L × R) :=
  adjust t a (H x.1) * adjust t b (K x.2)

theorem adjust_unit (t : ℝ) (a : Bool) (x : ℝ) :
    adjust t a x * conj (adjust t a x) = 1 := by cases a <;> simp [adjust,Pulse.wave_unit]

theorem gates_unit (H : L → ℝ) (K : R → ℝ) (t : ℝ) (a b : Bool) (x : L × R) :
    gates H K t a b x * conj (gates H K t a b x) = 1 := by
  simp only [gates,map_mul]
  rw [mul_mul_mul_comm,adjust_unit,adjust_unit,one_mul]

theorem joined (H : L → ℝ) (K : R → ℝ) (t : ℝ) (x : L × R) :
    gates H K t true true x = Pulse.wave (t * sumLaw H K x) := by
  simp [gates,adjust,sumLaw,mul_add,Pulse.wave_add]

theorem opposed {p q : ℝ} (ne : p ≠ q) :
    Pulse.wave (2/(p-q)*p) * conj (Pulse.wave (2/(p-q)*q)) = -1 := by
  have b : 2/(p-q)*p = 2/(p-q)*q + 2 := by
    field_simp [sub_ne_zero.mpr ne]
    ring
  have k : Pulse.wave 2 = -1 := by
    rw [show (2:ℝ) = charge true + charge true by norm_num [charge]]
    simp [Pulse.wave_add,Pulse.wave_turn,turn]
  rw [b,Pulse.wave_add,k,mul_right_comm,Pulse.wave_unit,one_mul]

namespace Laws
variable (J : Laws A B C D)

def showState (ρ : Table (A × B)) (τ : Table (C × D)) (t : ℝ) (a b : Bool) :=
  arrange (tensor (Pulse.kick (gates J.h J.k t a b) ρ) τ)

theorem simple (ρ : Table (A × B)) (τ : Table (C × D)) (t : ℝ) (a b : Bool)
    (x y : Lab A B C D) :
    J.showState ρ τ t a b x y =
    gates J.h J.k t a b (order x).1 * conj (gates J.h J.k t a b (order y).1) *
    (ρ (order x).1 (order y).1 * τ (order x).2 (order y).2) := by
  simp only [showState,arrange,tensor,withProgram,Pulse.kick,mul_assoc]

def scaleFor (x y : Lab A B C D) :=
  2/(J.clocks (order x).1 - J.clocks (order y).1)

theorem flips {ρ : Table (A × B)} {τ : Table (C × D)} {x y : Lab A B C D}
    (w : J.transition ρ τ x y) :
    let f := J.showState ρ τ (J.scaleFor x y)
    f false false x y - f true true x y =
      2 * (ρ (order x).1 (order y).1 * τ (order x).2 (order y).2) := by
  dsimp only
  rw [J.simple,J.simple,joined,joined]
  have h := opposed w.2.1
  change gates _ _ _ _ _ _ * _ * _ -
    Pulse.wave (J.scaleFor x y * J.clocks (order x).1) *
    conj (Pulse.wave (J.scaleFor x y * J.clocks (order y).1)) * _ = _
  unfold scaleFor
  rw [h]
  simp [gates,adjust]
  ring

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem normal {ρ : Table (A × B)} {τ : Table (C × D)} (s : State ρ) (u : State τ)
    (t : ℝ) (a b : Bool) : State (J.showState ρ τ t a b) :=
  arrange_state (tensor_state (Pulse.valid (gates_unit J.h J.k t a b) s) u)

end Laws

end ClockNetwork.Intervene.Visibility
