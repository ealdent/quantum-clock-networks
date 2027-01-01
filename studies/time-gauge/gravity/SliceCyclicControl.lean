import SliceCyclicLens

/-! # An arbitrarily placed open interval controls each interior value -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Cyclic
open Complex
variable {m d r τ L : ℝ} {z : ℂ}

def window (m τ L : ℝ) (z : ℂ) := exp ((L:ℂ) * (lens m τ z - 1))

theorem window_norm (m τ L : ℝ) (z : ℂ) :
    ‖window m τ L z‖ = Real.exp (L*((lens m τ z).re-1)) := by
  rw [window,norm_exp,Complex.re_ofReal_mul,sub_re,one_re]

theorem window_le (m : ℝ) (hp : 0 < τ) (hL : 0 ≤ L) (hz : 0 ≤ z.re) :
    ‖window m τ L z‖ ≤ 1 := by
  rw [window_norm,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr (lens_bound m hp hz))

theorem window_diff (m L : ℝ) (hp : 0 < τ) :
    DiffContOnCl ℂ (window m τ L) {z | 0 < z.re} := by
  apply DifferentiableOn.diffContOnCl
  intro w hw
  have hn : 0 ≤ w.re :=
    closure_minimal (s := {z : ℂ | 0 < z.re})
      (t := {z : ℂ | 0 ≤ z.re}) (fun w h => (show 0 < w.re from h).le)
      (isClosed_le continuous_const Complex.continuous_re) hw
  exact (((lens_diff m hp hn).sub_const 1).const_mul (L:ℂ)).cexp.differentiableWithinAt

theorem inside {F : ℂ → ℂ} (hp : 0 < τ) (hd : 0 < d) (hL : 0 ≤ L)
    (ha : DiffContOnCl ℂ F {z | 0 < z.re})
    (hb : ∀ ⦃z : ℂ⦄, 0 ≤ z.re → ‖F z‖ ≤ 1)
    (ht : ∀ t : ℝ, |t-m| < d → ‖F (t*I)‖ ≤ Real.exp (-L)) (hz : 0 ≤ z.re) :
    ‖F z‖ ≤ Real.exp (L*(τ^2/d^2-(lens m τ z).re)) := by
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (L*((lens m τ z).re-1)))).mp
  rw [← Real.exp_add,show L*((lens m τ z).re-1) + L*(τ^2/d^2-(lens m τ z).re) =
    L*(τ^2/d^2-1) by ring,← window_norm,← norm_mul]
  refine Confidence.half (F := fun z => window m τ L z * F z)
    ((window_diff m L hp).smul ha) ?_ ?_ hz
  · intro w hw
    rw [norm_mul]
    exact mul_le_one₀ (window_le m hp hL hw) (norm_nonneg _) (hb hw)
  intro t
  rw [norm_mul]
  have hw : 0 ≤ ((t:ℂ)*I).re := by simp
  rcases lt_or_ge |t-m| d with h|h
  · refine (mul_le_of_le_one_left (norm_nonneg _) (window_le m hp hL hw)).trans
      ((ht t h).trans (Real.exp_le_exp.mpr ?_))
    have hx : 0 ≤ L*(τ^2/d^2) := by positivity
    linarith
  · refine (mul_le_of_le_one_right (norm_nonneg _) (hb hw)).trans ?_
    rw [window_norm,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (boundary hd h) le_rfl) hL

#print axioms window_norm
#print axioms window_le
#print axioms window_diff
#print axioms inside

end Cyclic

end ADM.Slice
