import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A bounded analytic weight selecting a finite interval on the imaginary axis -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence
open Complex
variable {a L E C : ℝ} {z : ℂ} {F : ℂ → ℂ}

def kernel (a : ℝ) (z : ℂ) : ℂ := a / (a + z) + z / (36*a + z)

def mask (a L : ℝ) (z : ℂ) : ℂ := Complex.exp (- (L:ℂ) * kernel a z)

theorem positive_denoms (ha : 0 < a) (hz : 0 ≤ z.re) :
    (a:ℂ)+z ≠ 0 ∧ 36*(a:ℂ)+z ≠ 0 := by
  constructor <;> intro h <;> have he := congrArg Complex.re h <;>
    norm_num [Complex.add_re] at he <;> linarith

theorem mask_diff (ha : 0 < a) (L : ℝ) :
    DiffContOnCl ℂ (mask a L) {z : ℂ | 0 < z.re} := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hp : 0 ≤ z.re :=
    closure_minimal (s := {z : ℂ | 0 < z.re})
      (t := {z : ℂ | 0 ≤ z.re}) (fun w h => (show 0 < w.re from h).le)
      (isClosed_le continuous_const Complex.continuous_re) hz
  obtain ⟨h1,h2⟩ := positive_denoms ha hp
  apply DifferentiableAt.differentiableWithinAt
  unfold mask kernel
  fun_prop (disch := assumption)

theorem kernel_nonneg (ha : 0 < a) (hz : 0 ≤ z.re) : 0 ≤ (kernel a z).re := by
  have h₁ : 0 ≤ normSq ((a:ℂ)+z) := normSq_nonneg _
  have h₂ : 0 ≤ normSq (36*(a:ℂ)+z) := normSq_nonneg _
  have hz' : 0 ≤ z.im * z.im := mul_self_nonneg _
  norm_num [kernel,div_re]
  positivity

theorem kernel_boundary (a t : ℝ) :
    (kernel a (t * I)).re = a^2/(a^2+t^2) + t^2/((36*a)^2+t^2) := by
  norm_num [kernel,div_re,normSq_apply,pow_two]

theorem kernel_middle (ha : 0 < a) :
    (kernel a ((6*a : ℝ) : ℂ)).re = 2/7 := by
  have he : kernel a ((6*a : ℝ) : ℂ) = ((2/7:ℝ) : ℂ) := by
    unfold kernel
    push_cast
    have h : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    rw [show (a:ℂ)+6*a = 7*a by ring,show 36*(a:ℂ)+6*a = 42*a by ring]
    field_simp
    ring
  rw [he,ofReal_re]

theorem kernel_edge (ha : 0 < a) (t : ℝ) (he : |t| ≤ a ∨ 36*a ≤ |t|) :
    1/2 ≤ (kernel a (t*I)).re := by
  rw [kernel_boundary]
  rcases he with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_abs t,pow_le_pow_left₀ (abs_nonneg t) h 2]
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_abs t,pow_le_pow_left₀ (show 0 ≤ 36*a by positivity) h 2]

theorem mask_norm (a L : ℝ) (z : ℂ) :
    ‖mask a L z‖ = Real.exp (-L * (kernel a z).re) := by
  rw [mask,norm_exp,← ofReal_neg,re_ofReal_mul]

theorem mask_le_one (ha : 0 < a) (hL : 0 ≤ L) (hz : 0 ≤ z.re) :
    ‖mask a L z‖ ≤ 1 := by
  rw [mask_norm,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (kernel_nonneg ha hz)

#print axioms positive_denoms
#print axioms mask_diff
#print axioms kernel_nonneg
#print axioms kernel_boundary
#print axioms kernel_middle
#print axioms kernel_edge
#print axioms mask_norm
#print axioms mask_le_one

end Confidence

end ADM.Slice
