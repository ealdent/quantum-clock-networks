import Formal.ClockOddLateSharp
import Formal.ClockBandClockModes

/-!
If lower odd moments vanish, the next multiple-angle cosine has expectation exactly the odd moment times its leading Chebyshev coefficient. Prove the identity using only the cosine recursion.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPeak
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First)
open UnitaryClock (Model)
open Filter Topology
variable {X : Type} [Fintype X] {p q f g c r : X → ℝ}
variable {d m k n j : ℕ} {t a b : ℝ}
open Real (cos sin arccos)
open scoped Real
open scoped ComplexConjugate
variable {θ : X → ℝ} {R : ℝ}

def Quiet (p f : X → ℝ) (k : ℕ) := ∀ j < k, OddLag.moment p f (2*j+1) = 0
def cosLevels (θ : X → ℝ) (i : X) := cos (θ i)
def harmonicSum (p θ : X → ℝ) (j n : ℕ) :=
  ∑ i, p i * cosLevels θ i ^ j * cos (n * θ i)

theorem zero (p θ : X → ℝ) (j : ℕ) :
    harmonicSum p θ j 0 = OddLag.moment p (cosLevels θ) j := by simp [harmonicSum,OddLag.moment]

theorem one (p θ : X → ℝ) (j : ℕ) :
    harmonicSum p θ j 1 = OddLag.moment p (cosLevels θ) (j+1) := by
  simp [harmonicSum,OddLag.moment,cosLevels,pow_succ,mul_assoc]

theorem recurrence (p θ : X → ℝ) (j n : ℕ) :
    harmonicSum p θ j (n+2) = 2*harmonicSum p θ (j+1) (n+1) - harmonicSum p θ j n := by
  simp only [harmonicSum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h : cos (((n+2:ℕ):ℝ)*θ i) + cos ((n:ℝ)*θ i) =
      2 * cos (((n+1:ℕ):ℝ)*θ i) * cos (θ i) := by
    rw [Real.cos_add_cos]
    norm_num
    ring_nf
  rw [pow_succ,cosLevels]
  linear_combination p i * cos (θ i)^j * h

theorem leading (h : Quiet p (cosLevels θ) k) (r : j+n = 2*k+1) :
    harmonicSum p θ j n = (2:ℝ)^(n-1) * OddLag.moment p (cosLevels θ) (2*k+1) := by
  suffices v : ∀ i l, i+l ≤ 2*k+1 → Odd (i+l) →
      harmonicSum p θ i l = (2:ℝ)^(l-1) * OddLag.moment p (cosLevels θ) (i+l) by
    rw [v j n r.le (by rw [r];exact ⟨k,rfl⟩),r]
  intro i l
  induction l using Nat.strong_induction_on generalizing i with
  | h l ih =>
    intro b o
    match l with
    | 0 => simp [zero]
    | 1 => simp [one]
    | l+2 =>
      obtain ⟨a,e⟩ := o
      have m := ih (l+1) (by omega) (i+1) (by omega) ⟨a,by omega⟩
      have t := ih l (by omega) i (by omega) ⟨a-1,by omega⟩
      have y : OddLag.moment p (cosLevels θ) (i+l) = 0 := by
        rw [show i+l = 2*(a-1)+1 by omega,h _ (by omega)]
      rw [recurrence,m,t,y,mul_zero,sub_zero,show i+1+(l+1) = i+(l+2) by omega,
        Nat.add_sub_cancel,show l+2-1 = l+1 by omega,pow_succ']
      ring

end ClockNetwork.OddPeak
