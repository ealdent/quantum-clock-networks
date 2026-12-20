import Formal.ClockGridLawInterpolation

/-!
On the unit circle, conjugating the first n positive moments supplies the negative moments. Multiplication by the conjugate n-th power reduces identification to polynomial interpolation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridLaw
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead (spin)
open OddLag (wave mass center mean)
open scoped Real ComplexConjugate
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f : X → ℝ} {q g : Y → ℝ} {t : ℝ} {n k : ℕ}
variable {Z : X → ℂ} {W : Y → ℂ} {u v : ℂ}

def circle (Z : X → ℂ) := ∀ i, Z i * conj (Z i) = 1
def weights (p : X → ℝ) (i : X) : ℂ := p i
def tilt (p : X → ℝ) (Z : X → ℂ) (n : ℕ) (i : X) := (p i : ℂ) * conj (Z i) ^ n

theorem up (r : circle Z) (p : X → ℝ) (b : n ≤ k) :
    moment (tilt p Z n) Z k = moment (weights p) Z (k-n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le b
  simp only [moment,tilt,weights,Nat.add_sub_cancel_left,pow_add]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,← mul_assoc (_^_),← mul_pow,mul_comm (conj _),r,one_pow,one_mul]

theorem down (r : circle Z) (p : X → ℝ) (b : k ≤ n) :
    moment (tilt p Z n) Z k = conj (moment (weights p) Z (n-k)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le b
  simp only [moment,tilt,weights,Nat.add_sub_cancel_left,pow_add,map_sum,map_mul,
    Complex.conj_ofReal,map_pow]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,mul_comm _ (_^k),← mul_assoc (_^_),← mul_pow,r,one_pow,one_mul]

theorem unique (r : circle Z) (s : circle W)
    (b : Fintype.card X + Fintype.card Y ≤ 2*n+1)
    (a : ∀ j ≤ n, moment (weights p) Z j = moment (weights q) W j) :
    Same (weights p) Z (weights q) W := by
  have h : Same (tilt p Z n) Z (tilt q W n) W := by
    refine recover b fun j l => ?_
    rcases le_total j n with u|u
    · rw [down r _ u,down s _ u,a _ (Nat.sub_le _ _)]
    rw [up r _ u,up s _ u,a _ (by omega)]
  intro F
  have restore {I : Type} [Fintype I] {D : I → ℂ} (w : I → ℝ) (v : circle D) (i : I) :
      tilt w D n i * (D i ^ n * F (D i)) = weights w i * F (D i) := by
    rw [tilt,weights,mul_assoc,← mul_assoc (_^_),← mul_pow,mul_comm (conj _),v,one_pow,one_mul]
  simpa only [restore p r,restore q s] using h (fun z => z ^ n * F z)

end ClockNetwork.GridLaw
