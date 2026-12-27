import Frontiers.path_capacity.extensions.SelectionPair

/-! Partial selection still imposes a speed cost. For a kept fraction q ≥ 1/(1+cos x), two occupied energies must differ by at least 2x. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {C : Clock d} {μ : Measure Interval} [IsProbabilityMeasure μ] {q x : ℝ}

theorem centered (μ : Measure Interval) [IsProbabilityMeasure μ] (x : ℝ) (h : |x| ≤ π) :
    cos (|x|/2) ≤ (wave (-x/2)*phase μ x).re := by
  let f (t : Interval) := wave (-x/2)*wave (x*t.val)
  have u : Integrable f μ := sum_exists μ (by unfold f wave;fun_prop)
  have l : (fun _ : Interval => cos (|x|/2)) ≤ fun t => (f t).re := by
    intro t
    change cos (|x|/2) ≤ (wave (-x/2)*wave (x*t.val)).re
    rw [← wave_add,wave_re,← Real.cos_abs (-x/2+x*t.val)]
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [h,pi_pos])
    rw [show -x/2 + x*t.val = x*(t.val-1/2) by ring,abs_mul]
    have m : |t.val-1/2| ≤ 1/2 :=
      abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
    linarith only [mul_le_mul_of_nonneg_left m (abs_nonneg x)]
  have m := integral_mono (integrable_const _) u.re l
  rw [integral_re u] at m
  simpa [phase,f,integral_const_mul] using m

/-- A lower bound on the fraction kept forces pairwise energy separation
even if the clock has arbitrarily many active levels. -/
theorem separation (h : possibleAt C μ q) (v : x ≤ π/2) (k : 1 ≤ q*(1+cos x))
    {a b : C.active} (n : a ≠ b) : 2*x ≤ |b.val-a.val| := by
  by_contra! l
  let g := b.val-a.val
  have p : 0 < q := lt_of_le_of_ne h.1 (by rintro rfl;norm_num at k)
  have u : cos x < cos (|g|/2) :=
    strictAntiOn_cos ⟨by positivity,by linarith [show |g| < 2*x from l,pi_pos]⟩
      ⟨by linarith [abs_nonneg (b.val-a.val)],by linarith [pi_pos]⟩
      (by linarith [show |g| < 2*x from l])
  have t := u.trans_le (centered μ g (by unfold g;linarith))
  have r := mul_lt_mul_of_pos_left (add_lt_add_left t 1) p
  exact (not_lt.mpr (pair h n (-g/2))) (k.trans_lt r)

theorem gap (h : possibleAt C μ q) (v : x ≤ π/2) (k : 1 ≤ q*(1+cos x))
    {i j : Fin d} (a : 0 < C.p i) (b : 0 < C.p j) (n : C.energy i ≠ C.energy j) :
    x ≤ |(C.energy j-C.energy i)/2| := by
  let e : C.active := ⟨C.energy i,C.occupied a⟩
  let f : C.active := ⟨C.energy j,C.occupied b⟩
  have t : 2*x ≤ |C.energy j-C.energy i| :=
    separation h v k (a:=e) (b:=f) (fun h => n (congrArg Subtype.val h))
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith

end
end ChosenDate
