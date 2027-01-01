import SplitConformal

/-! # A signed smooth detector for the conformal response -/
noncomputable section
namespace ADM.Split.FlatPair.Conformal
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

/-- Grid pairing with the two intermediate sites in the mixed response. -/
def crossMean (w f ψ : R) (n : ℕ) : ℝ :=
  mean n (fun x => sample n ψ x *
    (sample n f (walk x 1) * sample n w (walk x 1)^6 +
     sample n f (walk x 2) * sample n w (walk x 2)^6))

def normMean (ψ : R) (n : ℕ) : ℝ :=
  mean n (fun x => sample n ψ x ^ 2)

/-- The signed step count stays fixed as the physical displacement vanishes. -/
theorem walk_mean_limit (ψ g : R) (i : ℤ) :
    Tendsto (fun n => mean n (fun x => sample n ψ x * sample n g (walk x i)))
      atTop (𝓝 (avg (ψ * g))) := by
  let k : Offset := fun j => if j = 0 then i else 0
  have hk : Tendsto (fun n => offset n k) atTop (𝓝 0) := (Near.fixed k).small
  refine ((Joint.const ψ).mul ((Joint.const g).translate hk)).mean_limit.congr fun n => ?_
  apply congrArg (mean n)
  funext x
  change eval (node n x) (ψ * translate (offset n k) g) = _
  rw [map_mul]
  exact congrArg (sample n ψ x * ·) (sample_translate n k g x)

theorem pair_mean_limit (ψ g : R) :
    Tendsto (fun n => mean n (fun x => sample n ψ x *
      (sample n g (walk x 1) + sample n g (walk x 2))))
      atTop (𝓝 (2 * avg (ψ * g))) := by
  rw [two_mul]
  refine ((walk_mean_limit ψ g 1).add (walk_mean_limit ψ g 2)).congr fun n => ?_
  rw [← map_add]
  apply congrArg (mean n)
  funext x
  rw [Pi.add_apply, mul_add]

/-- Neither sign nor nonvanishing of the lapse is needed for convergence. -/
theorem crossMean_limit (w f ψ : R) :
    Tendsto (crossMean w f ψ) atTop (𝓝 (2 * avg (ψ * (f * w^6)))) := by
  refine (pair_mean_limit ψ (f * w^6)).congr fun n => ?_
  unfold crossMean
  apply congrArg (mean n)
  funext x
  simp only [sample, map_mul, map_pow]

theorem normMean_limit (ψ : R) :
    Tendsto (normMean ψ) atTop (𝓝 (avg (ψ^2))) := by
  simpa only [normMean, sample, map_pow] using (Joint.const (ψ^2)).mean_limit

theorem crossMean_self_limit (w f : R) :
    Tendsto (crossMean w f (f * w^6)) atTop (𝓝 (2 * avg ((f * w^6)^2))) := by
  rw [sq]
  exact crossMean_limit w f _

/-- A single point of nonvanishing suffices, regardless of cancellations
in the spatial average of the signed response itself. -/
theorem detector_pos_of_point {w f : R} (x : Point) (hw : 0 < eval x w)
    (hf : eval x f ≠ 0) : 0 < avg ((f * w^6)^2) := by
  apply avg_pos_of_point _ (fun y => by rw [map_pow]; exact sq_nonneg _) x
  rw [map_pow, map_mul, map_pow]
  exact sq_pos_of_ne_zero (mul_ne_zero hf (pow_ne_zero _ hw.ne'))

theorem detector_pos {w f : R} (hw : ∀ x, 0 < eval x w) (hf : f ≠ 0) :
    0 < avg ((f * w^6)^2) := by
  obtain ⟨x,hx⟩ : ∃ x, eval x f ≠ 0 := by
    by_contra! h
    exact hf (eval_ext fun x => by rw [map_zero]; exact h x)
  exact detector_pos_of_point x (hw x) hx

theorem detector_bounds {w f : R} (hw : ∀ x, 0 < eval x w) (hf : f ≠ 0) :
    ∀ᶠ n in atTop, avg ((f * w^6)^2) < crossMean w f (f * w^6) n ∧
      0 < normMean (f * w^6) n ∧ normMean (f * w^6) n < 2 * avg ((f * w^6)^2) := by
  have hp := detector_pos hw hf
  have ht : avg ((f * w^6)^2) < 2 * avg ((f * w^6)^2) := by linarith
  exact ((crossMean_self_limit w f).eventually (lt_mem_nhds ht)).and
    (((normMean_limit _).eventually (lt_mem_nhds hp)).and
      ((normMean_limit _).eventually (gt_mem_nhds ht)))

#print axioms crossMean
#print axioms normMean
#print axioms walk_mean_limit
#print axioms pair_mean_limit
#print axioms crossMean_limit
#print axioms normMean_limit
#print axioms crossMean_self_limit
#print axioms detector_pos_of_point
#print axioms detector_pos
#print axioms detector_bounds

end ADM.Split.FlatPair.Conformal
