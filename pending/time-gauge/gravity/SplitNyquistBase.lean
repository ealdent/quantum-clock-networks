import SplitSystem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The two axial tensor symbols and their continuum consistency -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit Filter Real
open scoped Topology
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

/-- Squared frequency with two centered first differences in the pure term. -/
def oldSq (h k : ℝ) : ℝ :=
  (4 - 3 * cos (k*h)) * (sin (k*h) / h)^2

/-- Squared frequency with a nearest-neighbor second difference in the pure term. -/
def newSq (h k : ℝ) : ℝ :=
  (4 - 3 * cos (k*h) * cos (k*h/2)^2) * (2 * sin (k*h/2) / h)^2

theorem oldSq_symbol (h k : ℝ) :
    oldSq h k = 4 * (sin (k*h) / h)^2 - 3 * (sin (k*h) / h) * (sin (2*(k*h)) / (2*h)) := by
  rw [oldSq, sin_two_mul]
  ring

private theorem double_angle (x : ℝ) : sin x = 2 * sin (x/2) * cos (x/2) := by
  simpa only [show 2 * (x/2) = x by ring] using sin_two_mul (x/2)

theorem newSq_symbol (h k : ℝ) :
    newSq h k = 4 * (2 * sin (k*h/2) / h)^2 -
      3 * (sin (k*h) / h) * (sin (2*(k*h)) / (2*h)) := by
  rw [newSq, sin_two_mul, double_angle (k*h)]
  ring

/-- The replacement adds a nonnegative fourth-difference correction. -/
theorem difference (h k : ℝ) : newSq h k - oldSq h k = 16 * sin (k*h/2)^4 / h^2 := by
  rw [newSq_symbol, oldSq_symbol, double_angle (k*h)]
  linear_combination (norm := ring)
    (-16 * sin (k*h/2)^2 / h^2) * (sin_sq_add_cos_sq (k*h/2))

theorem oldSq_le_newSq (h k : ℝ) : oldSq h k ≤ newSq h k := by
  rw [← sub_nonneg, difference]
  positivity

theorem correction_le {h : ℝ} (hh : h ≠ 0) (k : ℝ) :
    newSq h k - oldSq h k ≤ h^2 * k^4 := by
  rw [difference, div_le_iff₀ (sq_pos_of_ne_zero hh)]
  calc
    16 * sin (k*h/2)^4 = 16 * (sin (k*h/2)^2)^2 := by ring
    _ ≤ 16 * ((k*h/2)^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) sin_sq_le_sq 2) (by norm_num)
    _ = h^2 * k^4 * h^2 := by ring

theorem mesh_punctured : Tendsto mesh atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨mesh_zero, Eventually.of_forall fun n => (mesh_pos n).ne'⟩

theorem centered_limit (k : ℝ) :
    Tendsto (fun h : ℝ => sin (k*h) / h) (𝓝[≠] 0) (𝓝 k) := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_mul k).sin.tendsto_slope_zero
  simpa only [zero_add, mul_zero, sin_zero, cos_zero, sub_zero, one_mul, mul_one,
    smul_eq_mul, div_eq_mul_inv, mul_comm] using hd

theorem cosine_limit (k : ℝ) :
    Tendsto (fun h : ℝ => cos (k*h)) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Continuous (fun h : ℝ => cos (k*h)) :=
    continuous_cos.comp (continuous_const.mul continuous_id)
  simpa only [mul_zero, cos_zero] using (hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))

theorem oldSq_limit (k : ℝ) : Tendsto (fun h : ℝ => oldSq h k) (𝓝[≠] 0) (𝓝 (k^2)) := by
  have h := ((tendsto_const_nhds (x := (4 : ℝ))).sub
    ((cosine_limit k).const_mul 3)).mul ((centered_limit k).pow 2)
  norm_num at h
  exact h

theorem newSq_limit (k : ℝ) : Tendsto (fun h : ℝ => newSq h k) (𝓝[≠] 0) (𝓝 (k^2)) := by
  have hs : Tendsto (fun h : ℝ => h^2 * k^4) (𝓝[≠] 0) (𝓝 0) := by
    have hs' : Continuous (fun h : ℝ => h^2 * k^4) := by fun_prop
    simpa using (hs'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hd : Tendsto (fun h : ℝ => newSq h k - oldSq h k) (𝓝[≠] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun h => sub_nonneg.mpr (oldSq_le_newSq h k))
      (eventually_mem_nhdsWithin.mono fun _ hh => correction_le hh k) hs
  simpa only [sub_add_cancel, zero_add] using hd.add (oldSq_limit k)

theorem oldSq_mesh (k : ℝ) : Tendsto (fun n => oldSq (mesh n) k) atTop (𝓝 (k^2)) :=
  (oldSq_limit k).comp mesh_punctured

theorem newSq_mesh (k : ℝ) : Tendsto (fun n => newSq (mesh n) k) atTop (𝓝 (k^2)) :=
  (newSq_limit k).comp mesh_punctured

#print axioms oldSq
#print axioms newSq
#print axioms oldSq_symbol
#print axioms newSq_symbol
#print axioms difference
#print axioms oldSq_le_newSq
#print axioms correction_le
#print axioms mesh_punctured
#print axioms centered_limit
#print axioms cosine_limit
#print axioms oldSq_limit
#print axioms newSq_limit
#print axioms oldSq_mesh
#print axioms newSq_mesh

end ADM.Split.Dispersion
