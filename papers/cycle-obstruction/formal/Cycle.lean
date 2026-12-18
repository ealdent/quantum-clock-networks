import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Product-branch obstruction on a cycle

Take three nonempty successive arcs with binary extremal choices. After fixing
everything off the cycle, collect the local factors along each arc into the
table at its starting junction. A factor depending only on one arc can be
included in the table as a factor depending only on one bit.

The input hypotheses are at the scalar branch level. The six nonconstant
corners have the same complex amplitude in each calibrated branch. Each
constant corner has unit summed probability and their branch vectors are
orthogonal. The two probes have at most unit summed probability. The probes
assign local bits 01 throughout, or 10 throughout, at the three junctions.
They need not be compatible configurations of edge occupations.

The result covers arbitrary finite branch sets. The reduction from covariant
channels, the hypotheses implied by saturation and the graph reduction are
outside this formalization.
-/

namespace ClockCycle

open Finset Complex
open scoped ComplexConjugate
noncomputable section

abbrev Table := Bool → Bool → ℂ

def corner (a b c : Table) (i j k : Bool) : ℂ :=
  a i j * b j k * c k i

def probe (a b c : Table) (i j : Bool) : ℂ :=
  a i j * b i j * c i j

/-- Products over the three singleton and the three complementary assignments. -/
theorem product_identities (a b c : Table) :
    corner a b c true false false * corner a b c false true false *
        corner a b c false false true =
      corner a b c false false false * probe a b c false true * probe a b c true false ∧
    corner a b c false true true * corner a b c true false true *
        corner a b c true true false =
      corner a b c true true true * probe a b c false true * probe a b c true false := by
  unfold corner probe
  constructor <;> ring

/-- The arithmetic-geometric mean inequality in cubic form. -/
lemma cubic_bound {x y z u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : u ^ 3 = x * y * z) : 3 * u ≤ x + y + z := by
  have hsum : 0 ≤ x + y + z := by positivity
  have hcube : (3 * u) ^ 3 ≤ (x + y + z) ^ 3 := by
    rw [mul_pow, h]
    apply sub_nonneg.mp
    have eqn : (x + y + z) ^ 3 - 3 ^ 3 * (x * y * z) =
        (x + y + z) * ((x - y)^2 + (y - z)^2 + (z - x)^2) / 2 +
          3 * (x * (y - z)^2 + y * (z - x)^2 + z * (x - y)^2) := by ring
    rw [eqn]
    positivity
  by_contra! hn
  exact (not_lt_of_ge hcube) (pow_lt_pow_left₀ hn hsum (by decide))

/-- Equal amplitudes at the six corners enforce a pointwise constraint. -/
theorem branch_bound (a b c : Table) (r : ℂ)
    (h1 : corner a b c true false false = r)
    (h2 : corner a b c false true false = r)
    (h3 : corner a b c false false true = r)
    (h4 : corner a b c false true true = r)
    (h5 : corner a b c true false true = r)
    (h6 : corner a b c true true false = r) :
    3 * normSq r ≤
      normSq (corner a b c false false false + corner a b c true true true) / 4 +
      normSq (probe a b c false true) + normSq (probe a b c true false) := by
  obtain ⟨hp, hq⟩ := product_identities a b c
  rw [h1, h2, h3] at hp
  rw [h4, h5, h6] at hq
  have h : r ^ 3 = (corner a b c false false false + corner a b c true true true) / 2 *
      probe a b c false true * probe a b c true false := by
    calc
      r ^ 3 = (r * r * r + r * r * r) / 2 := by ring
      _ = _ := by rw [congrArg₂ (· + ·) hp hq]; ring
  have e := congrArg normSq h
  simp only [map_pow, normSq_mul, normSq_div, normSq_ofNat] at e
  norm_num at e
  exact cubic_bound (div_nonneg (normSq_nonneg _) (by norm_num))
    (normSq_nonneg _) (normSq_nonneg _) e

variable {B : Type*} [Fintype B]

/-- Orthogonality of two branch vectors limits the norm of their sum. -/
lemma norm_add_sum (x y : B → ℂ)
    (hx : ∑ s, normSq (x s) = 1) (hy : ∑ s, normSq (y s) = 1)
    (hxy : ∑ s, x s * conj (y s) = 0) :
    ∑ s, normSq (x s + y s) = 2 := by
  have hre : ∑ s, (x s * conj (y s)).re = 0 := by
    rw [← Complex.re_sum, hxy, Complex.zero_re]
  simp only [normSq_add, sum_add_distrib, ← Finset.mul_sum, hx, hy, hre]
  norm_num

/-- Diagonal and off-diagonal completeness are incompatible with saturation. -/
theorem cycle_obstruction (a b c : B → Table) (r : B → ℂ)
    (h1 : ∀ s, corner (a s) (b s) (c s) true false false = r s)
    (h2 : ∀ s, corner (a s) (b s) (c s) false true false = r s)
    (h3 : ∀ s, corner (a s) (b s) (c s) false false true = r s)
    (h4 : ∀ s, corner (a s) (b s) (c s) false true true = r s)
    (h5 : ∀ s, corner (a s) (b s) (c s) true false true = r s)
    (h6 : ∀ s, corner (a s) (b s) (c s) true true false = r s)
    (hr : ∑ s, normSq (r s) = 1)
    (hx : ∑ s, normSq (corner (a s) (b s) (c s) false false false) = 1)
    (hy : ∑ s, normSq (corner (a s) (b s) (c s) true true true) = 1)
    (hxy : ∑ s, corner (a s) (b s) (c s) false false false *
        conj (corner (a s) (b s) (c s) true true true) = 0)
    (hp : ∑ s, normSq (probe (a s) (b s) (c s) false true) ≤ 1)
    (hq : ∑ s, normSq (probe (a s) (b s) (c s) true false) ≤ 1) :
    False := by
  have hadd := norm_add_sum
    (fun s => corner (a s) (b s) (c s) false false false)
    (fun s => corner (a s) (b s) (c s) true true true) hx hy hxy
  have h := sum_le_sum (s := univ) fun s _ =>
    branch_bound (a s) (b s) (c s) (r s)
      (h1 s) (h2 s) (h3 s) (h4 s) (h5 s) (h6 s)
  simp only [sum_add_distrib, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul, hr, hadd] at h
  linarith only [h, hp, hq]

variable {E : Type*} [Fintype E]

/-- Each index i labels a tested pair of normalized occupation blocks.
The relative phases in g are already chosen to align the real score. -/
def alignedScore (w : E → ℝ) (f g : E → B → ℂ) : ℝ :=
  ∑ i, w i * ∑ s, (f i s * conj (g i s)).re

/-- Twice the score deficit is a weighted sum of squared amplitude errors. -/
theorem deficit_identity (w : E → ℝ) (f g : E → B → ℂ)
    (hf : ∀ i, ∑ s, normSq (f i s) = 1)
    (hg : ∀ i, ∑ s, normSq (g i s) = 1) :
    (∑ i, w i * ∑ s, normSq (f i s - g i s)) =
      2 * ((∑ i, w i) - alignedScore w f g) := by
  unfold alignedScore
  rw [← sum_sub_distrib, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [normSq_sub, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, hf i, hg i]
  ring

/-- Saturation with strictly positive weights forces equality in every branch,
including all zero-amplitude branches. -/
theorem saturation_eq (w : E → ℝ) (f g : E → B → ℂ)
    (hw : ∀ i, 0 < w i)
    (hf : ∀ i, ∑ s, normSq (f i s) = 1)
    (hg : ∀ i, ∑ s, normSq (g i s) = 1)
    (hs : alignedScore w f g = ∑ i, w i) :
    ∀ i s, f i s = g i s := by
  have hzero := deficit_identity w f g hf hg
  rw [hs, sub_self, mul_zero] at hzero
  have hnn : ∀ i ∈ (univ : Finset E), 0 ≤ w i * ∑ s, normSq (f i s - g i s) :=
    fun i _ => mul_nonneg (hw i).le (sum_nonneg fun _ _ => normSq_nonneg _)
  intro i s
  have hrow := (sum_eq_zero_iff_of_nonneg hnn).mp hzero i (mem_univ i)
  have hsum := (mul_eq_zero.mp hrow).resolve_left (hw i).ne'
  have hb : ∀ t ∈ (univ : Finset B), 0 ≤ normSq (f i t - g i t) :=
    fun _ _ => normSq_nonneg _
  exact sub_eq_zero.mp (normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg hb).mp hsum s (mem_univ s)))

end
end ClockCycle

namespace ClockCycle
open Finset
noncomputable section

/-- Flux S, x = cos(S/3), reference z = cos(pi/6). This is the unnormalized
equal-share real score. The classical flux distribution is weighted before the
branch norm, so the mean of cos(S) is zero by completeness. -/
def share (x : ℝ) : ℝ := x/2 + x^2/2 - 1/4
def flux (x : ℝ) : ℝ := 4*x^3 - 3*x

theorem tangent (x z : ℝ) (hx : 1/2 ≤ x) (hz : 1/2 < z) (hz' : 4*z^2 = 3) :
    (6*(2*z-1)) * (share x - share z) ≤ flux x := by
  have h : flux x - (6*(2*z-1)) * (share x - share z) =
      (x-z)^2*(4*x+2*z+3) := by
    unfold flux share
    linear_combination z * hz'
  apply sub_nonneg.mp
  rw [h]
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem flux_average {J : Type*} [Fintype J] (p x : J → ℝ) (z : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hn : ∑ j, p j = 1)
    (hx : ∀ j, 1/2 ≤ x j) (hz : 1/2 < z) (hz' : 4*z^2 = 3)
    (hc : ∑ j, p j * flux (x j) = 0) :
    ∑ j, p j * share (x j) ≤ share z := by
  have h : ∑ j, 6*(2*z-1)*(p j * share (x j) - p j * share z) ≤
       ∑ j, p j * flux (x j) := by
    refine sum_le_sum (fun i _ => ?_)
    linarith only [mul_le_mul_of_nonneg_left (tangent (x i) z (hx i) hz hz') (hp i)]
  rw [hc, ← mul_sum, sum_sub_distrib, ← sum_mul, hn, one_mul] at h
  have hpos : 0 < 6*(2*z-1) := by linarith
  by_contra! hu
  exact not_lt_of_ge h (mul_pos hpos (sub_pos.mpr hu))

end
end ClockCycle
