import Litbody
import Atomalways

/- **An atom with two levels along the course of the light, with all numbers.** The levels are `ω` apart, and the light `z` acts on the atom by its dipole with the field `ε z`. If the state of the atom changes on the average by at most `y` at each time up to `T`, then the mean of the smaller one of `|ω| / 2` and `|ε z|`, taken with the weight of the atom, is at most the number in `atom_small`. Every constant is written out. No compactness is used, and the number of the waves does not occur. -/
namespace Atomcourse
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open Standstill (acts)
open Lawstands (Two)
open Movedatom (upper)
open Inquanta (flip)
open Pushed
open Courses Meanbound Bodycourse Drifting Answered Litbody

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {τ : ℝ → Ω → Ω} {R : ℝ → Two ≃ₗᵢ[ℂ] Two} {F : Ω → Two →L[ℂ] Two} {x r : Ω → Two} {E g : ℝ} {D : Submodule ℝ (Two →L[ℂ] Two)} {n : Ω → ℝ} {d K A L T s y ω : ℝ}

/-- **One state of the atom and one field.** The energy and the field together do at least the smaller one of `|ω| / 2` and `|ε|` to the state, with its weight. -/
theorem atom_point (ω ε : ℝ) (v : Two) : min (|ω| / 2) |ε| * ‖v‖ ^ 2 ≤ 2 * ‖acts ((ω : ℂ) • upper) (own v)‖ + ‖acts ((ω : ℂ) • upper + (ε : ℂ) • flip 1) (own v)‖ := by
  have g : ‖acts ((ε : ℂ) • flip 1) (own v)‖ ≤ ‖acts ((ω : ℂ) • upper + (ε : ℂ) • flip 1) (own v)‖ + ‖acts ((ω : ℂ) • upper) (own v)‖ := by
    have e : acts ((ε : ℂ) • flip 1) (own v) = acts ((ω : ℂ) • upper + (ε : ℂ) • flip 1) (own v) - acts ((ω : ℂ) • upper) (own v) := by rw [acts_plus]; abel
    rw [e]
    exact norm_sub_le _ _
  by_cases v0 : v = 0
  · rw [v0, norm_zero]
    have a1 := norm_nonneg (acts ((ω : ℂ) • upper) (own (0 : Two)))
    have a2 := norm_nonneg (acts ((ω : ℂ) • upper + (ε : ℂ) • flip 1) (own (0 : Two)))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    linarith
  have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr v0
  have one : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  have k := Atomalways.atom_hit one ω 1 (ε : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_one, mul_one] at k
  have k' := mul_le_mul_of_nonneg_right k (sq_nonneg ‖v‖)
  have b1 := pushed_le_acts ((ω : ℂ) • upper) v0
  have b2 := pushed_le_acts ((ε : ℂ) • flip 1) v0
  linarith

/-- The bounds grow with the size of the energy. -/
theorem rate_mono {hn hn' : ℝ} (le : hn ≤ hn') (y0 : 0 ≤ y) : rate hn d K y g ≤ rate hn' d K y g := by
  unfold rate
  have k := mul_le_mul_of_nonneg_right le y0
  linarith

/-- **The atom, with all numbers.** -/
theorem atom_small [SFinite μ] {ε : Ω → ℝ} (lit : Lit μ τ R F x r E g ((ω : ℂ) • upper) D n d K A L T s) (hF : ∀ z, F z = (ε z : ℂ) • flip 1) (y0 : 0 ≤ y) (still : Hardly μ τ x T y) :
    Atmost μ (fun z => min (|ω| / 2) |ε z| * ‖x z‖ ^ 2) (3 * (2 * |ω| * y + 2 * d * (√2 * K * √y) + 2 * g) + 2 * ((y + 2 * A) / T) + 2 * (L * s) + y / s) := by
  have hn0 := norm_nonneg ((ω : ℂ) • upper)
  have a0 := byenergy_pos hn0 lit.seen.d0 lit.seen.K0 lit.A0 (lit.s0.trans_le lit.sT) y0 lit.g0
  have b0 := byforce_pos hn0 lit.seen.d0 lit.seen.K0 lit.L0 lit.s0 y0 lit.g0
  have mα := energy_meas ((ω : ℂ) • upper) lit.seen.state
  have tot := ((lit.energy y0 still).const_mul zero_le_two).add (lit.force y0 still) (mα.const_mul 2) (by positivity) b0
  refine (tot.weaken ?_).mono fun z => ?_
  · have k := rate_mono (d := d) (K := K) (g := g) (Atomalways.energy_small ω) y0
    unfold byenergy byforce
    unfold rate at k ⊢
    linarith
  · have k := atom_point ω (ε z) (x z)
    rw [← hF z] at k
    exact k

#print axioms atom_point
#print axioms rate_mono
#print axioms atom_small
end Atomcourse
