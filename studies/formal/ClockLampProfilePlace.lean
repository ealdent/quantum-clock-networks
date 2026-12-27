import Formal.ClockLampProfileDuplicate

/-!
One visit near every original clock row in every requested
chronological bin. Choose the time table before choosing the
final fractions. The weights remain free in later steps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]
variable {a d z ε : ℝ} {n : ℕ}
variable (R : Rule levels a A)

open LampFrame

def flat (n : ℕ) : Draw (Fin (n+1)) where
  prob _ := 1 / ((n:ℝ)+1)
  positive _ := by positivity
  total := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      mul_one_div,div_self (by positivity)]

def Hits (ε : ℝ) (t : A × J → ℝ) :=
  ∀ i j k, ‖LampLimit.dial levels a (t (i,j)) k -
    LampLimit.dial levels a (R.time i) k‖ < ε

theorem places (n : ℕ) (z : ℝ) (l : 0 ≤ d) (e : 0 < ε) :
    ∃ t : A × Fin (n+1) → ℝ, Hits R ε t ∧ (∀ i, t i < z) ∧
      ∀ i j, i.2 < j.2 → t i+d < t j := by
  let D := duplicate R (fun _ => flat n)
  let o := fun i : A × Fin (n+1) => n - i.2.val
  obtain ⟨t,x,y,w⟩ := revisit (reachable D) e o z l
  exact ⟨t,fun i j => w (i,j),x,fun i j g => y i j (by unfold o; omega)⟩

theorem close {t : A × J → ℝ} (q : Hits R ε t) (w : A → Draw J) :
    Close (phases (duplicate R w)) a ε t := fun i => q i.1 i.2

end ClockNetwork.LampProfile
