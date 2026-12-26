import Formal.ClockInterveneProbe
import Formal.ClockInterveneWait

/-! A fresh choice of waiting period and a random clock reading are
different experiments. The choice must have no other path to the detector.
All subsequent operations can be included in the same response function. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open scoped Real
open Complex

/-- An arbitrary total Hamiltonian in an energy eigenbasis, including
all possible accessible memory. Different downstream responses are
permitted for different private questions, not for different waits. -/
theorem imposed {X : Type} {E : X → ℝ} {ρ : Sector.Table X}
    (h : Sector.Invariant E ρ) (downstream : Bool → Bool → Sector.Table X → ℝ)
    (i j : Bool) (t u : ℝ) :
    downstream i j (Sector.free E t ρ) = downstream i j (Sector.free E u ρ) := by
  rw [Sector.no_evolution h,Sector.no_evolution h]

/-- Robust version. The amount the nominally stationary source can
change in the *tested response* is d. Other routes from the delay choice
and miscalibration cost at most a and b in the two arms. -/
theorem delay_margin (p q r s a b d : ℝ) (x : |p-r| ≤ a) (y : |q-s| ≤ b)
    (fixed : |r-s| ≤ d) : |p-q| ≤ a + b + d := by
  rw [abs_le] at *
  constructor <;> linarith

theorem imposed_floor {X : Type} {E : X → ℝ} {ρ : Sector.Table X}
    (h : Sector.Invariant E ρ) (downstream : Bool → Bool → Sector.Table X → ℝ)
    (i j : Bool) {ε : ℝ}
    (fits : ∀ t ∈ ({0,π} : Set ℝ), |(born (dm (timed i j t)) (accept i j)).re -
      downstream i j (Sector.free E t ρ)| ≤ ε) : 1/2 ≤ ε := by
  have a := fits 0 (by simp)
  have b := fits π (by simp)
  rw [(two_delays i j).1,imposed h downstream i j 0 π] at a
  rw [(two_delays i j).2] at b
  linarith [(abs_le.mp a).2,(abs_le.mp b).1]

/-- On the prepared subspace only, two signed flips reverse the result
just as a half-period wait does. The pulses are local interventions, not
a change in the external waiting schedule on an arbitrary input. -/
theorem wait_by_controls (i j : Bool) :
    timed i j π = trial (!i) (!j) ready := by
  have a : tick π = -1 := by rw [tick,exp_mul_I,← ofReal_cos,← ofReal_sin]; simp
  rw [timed,a,trial,trial,drive_labels,drive_labels]
  congr 1
  funext x y
  cases i <;> cases j <;> cases x <;> cases y <;>
    norm_num [running,hand,push,StillGround.sign,ready]

end ClockNetwork.Intervene.Relay
