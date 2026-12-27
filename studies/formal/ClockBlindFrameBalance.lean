import Formal.ClockBlindFrameCenter
import Formal.ClockBandClockRoot

/-!
Only terms with equal counts of zero labels on the row and column can survive averaging. A single physical phase of order one more than the port count suffices.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open CycleProbe (changeBasis)
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real
variable {I X : Type} [Fintype I] [Fintype X]
variable {U V W : Mat X} {L : X → ℝ} {A B : Mat (I → X)} {M : Operator (I → Lab)}
variable {p t a : ℝ} {d : I → ℝ}
local instance (priority := 2000) : DecidableEq (I → X) := fun x y => Classical.propDecidable (x=y)
variable {Y : Mat Lab} {R D : Mat (I → Lab)}

local instance (priority := 2100) : DecidableEq Lab := fun x y => Classical.propDecidable (x=y)

def charge (i : Lab) : ℕ := if i.1 = 0 then 1 else 0

def count (x : I → Lab) := ∑ i, charge (x i)

def turn (m : ℕ) := UnitaryClock.phases (fun i : Lab => (charge i:ℝ)) (BandClock.tick m)

theorem size (x : I → Lab) : count x < Fintype.card I + 1 := by
  have h : count x ≤ ∑ _i : I, (1:ℕ) := by
    apply Finset.sum_le_sum
    intro i _
    unfold charge
    split <;> omega
  simpa using Nat.lt_succ_of_le h

theorem clean (m : ℕ) (x : Lab) : turn m x x = BandClock.root m ^ charge x := by
  rw [turn,UnitaryClock.phases,Matrix.diagonal_apply_eq,BandClock.root,ToneRead.power]

theorem on_all (I : Type) [Fintype I] (m : ℕ) :
    repeatOn I (turn m) = Matrix.diagonal (fun x => BandClock.root m ^ count x) := by
  ext x y
  by_cases e : x=y
  · subst y
    rw [Matrix.diagonal_apply_eq,repeatOn,RayFrame.joint,count,← Finset.prod_pow_eq_pow_sum]
    exact prod_congr rfl (fun i _ => clean m _)
  rw [Matrix.diagonal_apply_ne _ e,repeatOn,RayFrame.joint]
  obtain ⟨i,u⟩ := Function.ne_iff.mp e
  apply Finset.prod_eq_zero (mem_univ i)
  rw [turn,UnitaryClock.phases,Matrix.diagonal_apply_ne _ u]

theorem balanced (q : Fixed (group I) R) {x y : I → Lab} (r : R x y ≠ 0) :
    count x = count y := by
  let m := Fintype.card I + 1
  have h : Allowed (total clock) (turn m) := ShellSign.phase_allowed _ _ _
  have g := q (repeatOn I (turn m)) ⟨_,h,rfl⟩
  rw [on_all] at g
  have u := UnitaryAverage.diagonal g r
  exact (BandClock.primitive (Nat.succ_pos _)).pow_inj (size x) (size y) u

/-- The same linear functional works for every trial that the original detector wins.
The two free origins are available only after taking this invariant functional. -/
theorem reduce (M : Operator (I → Lab)) :
    ∃ R : Mat (I → Lab), Fixed (group I) R ∧
      (∀ x y, R x y ≠ 0 → count x = count y) ∧
      ∀ (d : I → ℝ) (p : ℝ), p ∈ Set.Icc (0:ℝ) 1 → Wins d M p →
        ∀ a b Y, Allowed (total clock) Y →
          value R (ShellSign.inputs clock (qubit p) (-d) b Y) <
            value R (ShellSign.inputs clock (qubit p) d a Y) ∧
          value R (ShellSign.inputs clock (qubit (1-p)) d a Y) <
            value R (ShellSign.inputs clock (qubit (1-p)) (-d) b Y) := by
  obtain ⟨R,r,q⟩ := UnitaryAverage.exists_fixed (actions I) (mat M)
  exact ⟨R,q,fun _ _ g => balanced q g,fun _ _ h w a b _ g =>
    ⟨center r q w g a b,mirror r q w h g a b⟩⟩

end ClockNetwork.BlindFrame
