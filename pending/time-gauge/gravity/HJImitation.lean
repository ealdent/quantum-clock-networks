import HJFit
import HJUVSample

/-! # Equal-time degeneracy with mode-dependent cubic data

Changing the magnitude of the expansion rate at fixed scale factor
can be compensated exactly, at every positive frequency. For the
same sign of the expansion rate the normalized responses agree as
well, so a leading ultraviolet limit at either sign of i is preserved.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 620000

def imitate (c c' a k : ℝ) (d : ℂ) := fit c' a k (modeWidth c a k d)

variable {c c' a k : ℝ} {d p : ℂ}

theorem imitate_exact (hc : c ≠ 0) (hc' : c' ≠ 0) (ha : 0 < a) (hk : 0 < k)
    (hd : 0 < c*d.im) : 0 < c'*(imitate c c' a k d).im ∧
      modeWidth c' a k (imitate c c' a k d) = modeWidth c a k d := by
  have hp := (modeWidth_pos hc ha hk d).mpr hd
  exact ⟨fit_sign hc' ha hk hp, fit_exact hc' ha hk hp⟩

theorem modeWidth_scaled (hc : c ≠ 0) (ha : 0 < a) (hk : 0 < k) (d : ℂ) :
    modeWidth c a k d =
      ((c / |c| * (a^2*k/2) : ℝ) : ℂ) * scaled d (modeArg c a k) := by
  have h := Complex.ofReal_ne_zero.mpr (modeArg_pos hc ha hk).ne'
  have e : c / |c| * (a^2*k/2) = (c*a^3/8) * modeArg c a k := by
    rw [modeArg]
    field_simp
    norm_num
  rw [modeWidth, e, Complex.ofReal_mul, scaled]
  field_simp

private theorem sign_eq (hs : 0 < c*c') : c / |c| = c' / |c'| := by
  rcases mul_pos_iff.mp hs with ⟨hc,hc'⟩ | ⟨hc,hc'⟩
  · rw [abs_of_pos hc, abs_of_pos hc', div_self hc.ne', div_self hc'.ne']
  · rw [abs_of_neg hc, abs_of_neg hc', div_neg, div_neg, div_self hc.ne,
      div_self hc'.ne]

theorem imitate_scaled (hs : 0 < c*c') (ha : 0 < a) (hk : 0 < k) (hd : 0 < c*d.im) :
    scaled (imitate c c' a k d) (modeArg c' a k) = scaled d (modeArg c a k) := by
  have hc := left_ne_zero_of_mul hs.ne'
  have hc' := right_ne_zero_of_mul hs.ne'
  have e := (imitate_exact hc hc' ha hk hd).2
  rw [modeWidth_scaled hc' ha hk, modeWidth_scaled hc ha hk, sign_eq hs] at e
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)) e

variable {ι : Type*} {l : Filter ι} {freq : ι → ℝ}

theorem modeArg_top (hc : c ≠ 0) (ha : 0 < a) (hf : Tendsto freq l atTop) :
    Tendsto (fun n => modeArg c a (freq n)) l atTop := by
  refine (hf.atTop_mul_const (show 0 < 4/(|c| * a) by positivity)).congr'
    (Eventually.of_forall fun n => ?_)
  change freq n * (4/(|c| * a)) = 4*freq n/(|c| * a)
  ring

/-- Any admissible family can be matched. The leading normalized
ultraviolet condition is equivalent on the two families, even along
arbitrary discrete samples tending to infinity. -/
theorem imitate_uv {D : ι → ℂ} (hs : 0 < c*c') (ha : 0 < a)
    (hf : Tendsto freq l atTop) (hd : ∀ᶠ n in l, 0 < c*(D n).im) (hp : p^2 = -1) :
    Tendsto (fun n => imitate c c' a (freq n) (D n)) l (𝓝 p) ↔ Tendsto D l (𝓝 p) := by
  rw [← sampled_iff hp (modeArg_top (right_ne_zero_of_mul hs.ne') ha hf),
    ← sampled_iff (d := D) hp (modeArg_top (left_ne_zero_of_mul hs.ne') ha hf)]
  apply tendsto_congr'
  filter_upwards [hd, hf.eventually (eventually_gt_atTop 0)] with n hn hn'
  exact imitate_scaled hs ha hn' hn

/-- For reference data p = ±i, the new family matches the entire
complex width at every positive frequency and has the same UV limit. -/
theorem imitation_exists (hs : 0 < c*c') (ha : 0 < a) (hp : p^2 = -1) (hd : 0 < c*p.im) :
    ∃ D : ℝ → ℂ, (∀ k, 0 < k → 0 < c'*(D k).im ∧
      modeWidth c' a k (D k) = modeWidth c a k p) ∧ Tendsto D atTop (𝓝 p) := by
  refine ⟨fun k => imitate c c' a k p, ?_, ?_⟩
  · exact fun _ hk => imitate_exact (left_ne_zero_of_mul hs.ne')
      (right_ne_zero_of_mul hs.ne') ha hk hd
  · exact (imitate_uv (D := fun _ => p) hs ha tendsto_id (Eventually.of_forall fun _ => hd)
      hp).mpr tendsto_const_nhds

#print axioms imitate_exact
#print axioms modeWidth_scaled
#print axioms imitate_scaled
#print axioms modeArg_top
#print axioms imitate_uv
#print axioms imitation_exists
end ADM.Quantum.HJ.Riccati
