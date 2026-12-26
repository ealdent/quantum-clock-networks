import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- The Hilbert vector h is H x, and b is the arclength multiplier divided by two. -/
noncomputable section
namespace PathFlux
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem equal_norm_turn (u v h : E) (p b : ℝ) (hp : 0 < p)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (jump : p • h = b • (u - v)) :
    2*b*inner ℝ u h = p*‖h‖^2 ∧ 2*b*inner ℝ v h = -p*‖h‖^2 := by
  have a := congrArg (fun z => inner ℝ (u+v) z) jump
  have d := congrArg (fun z => inner ℝ z h) jump
  simp only [inner_smul_right, inner_sub_right, inner_add_left,
    real_inner_self_eq_norm_sq, hu, hv, real_inner_comm v u] at a
  simp only [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq] at d
  have hz : inner ℝ u h + inner ℝ v h = 0 := by
    apply (mul_eq_zero.mp (show p * (inner ℝ u h + inner ℝ v h) = 0 by
      linear_combination a)).resolve_left hp.ne'
  constructor
  · linear_combination b * hz - d
  · linear_combination b * hz + d

theorem launch (v h : E) (p b : ℝ) (hv : ‖v‖ = 1)
    (jump : p • h = (-b) • v) :
    p^2*‖h‖^2 = b^2 ∧ p*inner ℝ v h = -b := by
  have a := congrArg (fun z => inner ℝ z z) jump
  have d := congrArg (fun z => inner ℝ v z) jump
  simp only [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hv] at a d
  constructor
  · linear_combination a
  · linear_combination d

-- For q(s) = <x(s),H x(s)> on a great circle starting at q(0)=0,
-- a = <v(0),H x(0)> and d = <v(0),H v(0)>.
theorem next_zero (a d s c : ℝ) (hs : 0 < s) (circle : c^2+s^2=1)
    (zero : 2*c*s*a + s^2*d = 0) :
    (c^2-s^2)*a+c*s*d = -a := by
  have f : 2*c*a + s*d = 0 := by
    apply (mul_eq_zero.mp (show s * (2*c*a + s*d) = 0 by
      linear_combination zero)).resolve_left hs.ne'
  linear_combination c*f - a*circle

theorem contact_forced (u v h : E) (p b : ℝ) (hp : 0 ≤ p) (hb : 0 < b)
    (incoming : 0 < inner ℝ u h) (outgoing : inner ℝ v h ≤ 0)
    (jump : p • h = b • (u - v)) : 0 < p := by
  have d := congrArg (fun z => inner ℝ z h) jump
  simp only [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq] at d
  by_contra! he
  rw [le_antisymm he hp, zero_mul] at d
  exact (mul_pos hb (sub_pos.mpr (lt_of_le_of_lt outgoing incoming))).ne d

theorem turn_cost (u v h : E) (p b a : ℝ) (hb : 0 < b)
    (flux : p*‖h‖^2 = 2*b^2/a) (jump : p • h = b • (u-v)) :
    ‖u-v‖^2 = 2*p/a := by
  have d := congrArg (fun z => inner ℝ z z) jump
  simp only [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq] at d
  apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
  linear_combination p*flux - d

theorem sum_flux {ι : Type*} (I : Finset ι) (m : ι → ℝ) (a b : ℝ)
    (each : ∀ i ∈ I, m i = 2*b^2/a) :
    b^2/a + (∑ i ∈ I, m i) + b^2/a = 2*(I.card+1:ℝ)*b^2/a := by
  rw [sum_congr rfl each, sum_const, nsmul_eq_mul]
  ring

end PathFlux
#print axioms PathFlux.equal_norm_turn
#print axioms PathFlux.launch
#print axioms PathFlux.next_zero
#print axioms PathFlux.contact_forced
#print axioms PathFlux.turn_cost
#print axioms PathFlux.sum_flux
