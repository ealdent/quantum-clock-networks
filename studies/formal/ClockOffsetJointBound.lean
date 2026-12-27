import Formal.ClockOffsetJoint

/-!
The forced state has energy E. Every orthogonal state
pays at least the device floor plus a times the pinned
gap. Splitting off the forced state yields an inequality
for arbitrary inputs on both sides of the transition.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
variable (A B : Family (ZMod d) X) (φ ψ : Source d) (F : Operator (Device d X)) (a : ℝ)
variable {E b : ℝ} (s : Conserving A B F E) (f : Lower F b) (ha : 0 ≤ a)
variable (h : weight φ = 1) (k : weight ψ = 1) (q : Profile) (u : Space d X → ℂ)
include f ha h k

theorem joint_orthogonal (o : dot (prepare A B φ ψ) u = 0) :
    (b+a*q.level)*weight u ≤ value A B φ ψ F a u := by
  have g := stability A B φ ψ u h k q
  rw [o,map_zero,sub_zero] at g
  have w : Lower (liftDevice F) b := lower_hold _ _ (lower_hold _ _ f)
  rw [components,add_mul,mul_assoc a]
  exact add_le_add (w u) (mul_le_mul_of_nonneg_left g ha)

include s
theorem joint_bound :
    E * Complex.normSq (dot (prepare A B φ ψ) u) +
      (b+a*q.level)*(weight u - Complex.normSq (dot (prepare A B φ ψ) u)) ≤
        value A B φ ψ F a u := by
  have g := (ground A B φ ψ h k).1
  have p := joint_orthogonal A B φ ψ F a f ha h k q
    (removed (prepare A B φ ψ) u) (perpendicular _ u g)
  rw [value,removed_mass _ _ g,removed_energy _ _ _ _ g (joint_sym _ _ _ _ _ _ s.herm)
    (target_sector A B φ ψ F a s h k)] at p
  exact (le_sub_iff_add_le'.mp p)

theorem joint_min :
    min E (b+a*q.level)*weight u ≤ value A B φ ψ F a u := by
  have t : 0 ≤ weight u - Complex.normSq (dot (prepare A B φ ψ) u) := by
    rw [← removed_mass _ u (ground A B φ ψ h k).1]
    exact weight_nn _
  refine le_trans ?_ (joint_bound A B φ ψ F a s f ha h k q u)
  have g := mul_le_mul_of_nonneg_right (min_le_left E (b+a*q.level))
    (Complex.normSq_nonneg (dot (prepare A B φ ψ) u))
  have r := mul_le_mul_of_nonneg_right (min_le_right E (b+a*q.level)) t
  linarith only [g,r]

end ClockNetwork.Offset
