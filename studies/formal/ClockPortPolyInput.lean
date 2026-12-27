import Formal.ClockPortPolyCell

/-!
The physical preparation embeds the two coordinates in matching pairs of basis labels. Only those entries can be nonzero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortPoly
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (clock qubit binary weights vector)
open ShellSign (Allowed)
open UnitaryClock (total localLaw)
open ToneRead (spin)
open scoped Matrix ComplexConjugate Real
open Polynomial
variable {m n : ℕ} {f g : ℝ → ℝ} {p q : ℝ} {J I : Type} [Fintype I]
variable {U V : ℝ → Bool → ℂ} {a b c z : ℂ}
variable {d : I → ℝ} {t : ℝ} {M : Operator (I → Lab)}

def sample (t p : ℝ) (s : Bool) :=
  UnitaryClock.source clock (ray (qubit p)) (origin s+t)

theorem image (A : Mat (Fin 2)) (i j : Lab) :
    FrameShell.send (UnitaryClock.embed clock) A i j =
      if i.1=i.2 ∧ j.1=j.2 then A i.1 j.1 else 0 := by
  by_cases a : i.1=i.2 <;> by_cases b : j.1=j.2 <;>
    simp [FrameShell.send,UnitaryClock.embed,OddFlip.clock,OddFlip.diagonal,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,a,b]

theorem local_entry (t p : ℝ) (s : Bool) (i j : Lab) :
    sample t p s i j =
      if i.1=i.2 ∧ j.1=j.2 then cell p t s i.1 j.1 else 0 := by
  rw [sample,UnitaryClock.source,ExchangeRead.shifted,EnergyShell.rotate,image]
  split
  · rfl
  simp

theorem affine (t : ℝ) (i j : Lab) : Entry (fun p s => sample t p s i j) := by
  by_cases w : i.1=i.2 ∧ j.1=j.2
  · refine ⟨diag 0 i.1 j.1,diag 1 i.1 j.1 - diag 0 i.1 j.1,fringe t i.1 j.1,fun p h s => ?_⟩
    simp only [local_entry,if_pos w,explicit p h]
    have a (x y : Fin 2) :
        diag p x y = diag 0 x y + p * (diag 1 x y - diag 0 x y) := by
      fin_cases x <;> fin_cases y <;> simp [diag,weights]
      ring
    rw [a]
  exact ⟨0,0,0,fun p _ s => by simp [local_entry,w]⟩

theorem endpoint (e : p=0 ∨ p=1) (t u : ℝ) (s : Bool) : sample t p s = sample u p s := by
  have h : p ∈ Set.Icc (0:ℝ) 1 := by rcases e with rfl|rfl <;> norm_num
  have g : atSign p s = 0 := by rcases e with rfl|rfl <;> simp [atSign,amplitude]
  ext i j
  simp only [local_entry,explicit p h,g,Complex.ofReal_zero,zero_mul,add_zero]

end ClockNetwork.PortPoly
