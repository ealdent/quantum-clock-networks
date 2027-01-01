import SliceConfidenceWeight

/-! # A finite interval bound for bounded analytic survival amplitudes -/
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

theorem half (hd : DiffContOnCl ℂ F {z | 0 < z.re})
    (hb : ∀ ⦃z : ℂ⦄, 0 ≤ z.re → ‖F z‖ ≤ 1)
    (ht : ∀ t : ℝ, ‖F (t * I)‖ ≤ C) (hz : 0 ≤ z.re) : ‖F z‖ ≤ C := by
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real hd
    ⟨0, by norm_num, 0, .of_bound 1 ?_⟩ ?_ ht hz
  · refine eventually_inf_principal.mpr (Eventually.of_forall ?_)
    intro w hw
    simpa using hb (z := w) (le_of_lt hw)
  · apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact hb (by rwa [ofReal_re])

theorem selected (ha : 0 < a) (hL : 0 ≤ L)
    (hd : DiffContOnCl ℂ F {z | 0 < z.re})
    (hb : ∀ ⦃z : ℂ⦄, 0 ≤ z.re → ‖F z‖ ≤ 1)
    (ht : ∀ t : ℝ, a < |t| → |t| < 36*a → ‖F (t*I)‖ ≤ Real.exp (-L/2)) :
    Real.exp (-L * (2/7)) * ‖F (6*a : ℝ)‖ ≤ Real.exp (-L/2) := by

  have h : DiffContOnCl ℂ (fun z => mask a L z * F z) {z | 0 < z.re} :=
    (mask_diff ha L).smul hd
  rw [← kernel_middle ha,← mask_norm,← norm_mul]
  refine half (F := fun z => mask a L z * F z) (z := ((6*a:ℝ):ℂ)) h ?_ ?_ (by rw [ofReal_re]; positivity)
  · intro w hw
    rw [norm_mul]
    exact mul_le_one₀ (mask_le_one ha hL hw) (norm_nonneg _) (hb hw)
  · intro t
    have hw : 0 ≤ ((t:ℂ)*I).re := by simp
    rw [norm_mul]
    by_cases he : |t| ≤ a ∨ 36*a ≤ |t|
    · refine (mul_le_of_le_one_right (norm_nonneg _) (hb hw)).trans ?_
      rw [mask_norm,Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (kernel_edge ha t he) hL]
    · push Not at he
      exact (mul_le_of_le_one_left (norm_nonneg _) (mask_le_one ha hL hw)).trans
        (ht t he.1 he.2)

theorem window (ha : 0 < a) (hC : 0 ≤ C)
    (hd : DiffContOnCl ℂ F {z | 0 < z.re})
    (hb : ∀ ⦃z : ℂ⦄, 0 ≤ z.re → ‖F z‖ ≤ 1)
    (hm : Real.exp (-(6*a) * E) ≤ ‖F (6*a : ℝ)‖)
    (ht : ∀ t : ℝ, a < |t| → |t| < 36*a → ‖F (t*I)‖ ≤ C) :
    Real.exp (-14*a*E) ≤ C := by
  have h1 := hm.trans (hb (by rw [ofReal_re]; positivity))
  rw [Real.exp_le_one_iff] at h1
  by_contra! hc
  obtain ⟨D,hD,hd'⟩ := exists_between hc
  have hpos : 0 < D := hC.trans_lt hD
  have hle : D < 1 := hd'.trans_le (Real.exp_le_one_iff.mpr (by linarith))
  let L := -2 * Real.log D
  have he : Real.exp (-L/2) = D := by
    rw [show -L/2 = Real.log D by unfold L; ring,Real.exp_log hpos]
  have hp : 0 ≤ L := mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (Real.log_nonpos hpos.le hle.le)
  have h := selected ha hp hd hb (fun t hl hu =>
    (ht t hl hu).trans (by rw [he]; exact hD.le))

  have hh := (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans h
  rw [← Real.exp_add,Real.exp_le_exp] at hh
  rw [← he,Real.exp_lt_exp] at hd'
  linarith

#print axioms half
#print axioms selected
#print axioms window

end Confidence

end ADM.Slice
