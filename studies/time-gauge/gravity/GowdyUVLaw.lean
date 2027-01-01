import GowdyUVBound
import HJSampleFinite

/-!
# Position statistics at a single time

At time s the scaled pair (y,y′/k) has equal quadrature variance
1/(2k). We take one independent real harmonic per k. The laws below
are laws of the observed positions on the entire sequence space.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Real MeasureTheory ProbabilityTheory Filter ADM.Quantum.HJ
open scoped Topology
set_option maxHeartbeats 770000

def spread (s t : ℝ) (n : ℕ) := √((scaled (freq n) s t).position)
def sigmaY (s t : ℝ) (n : ℕ) := spread s t n / √(2 * freq n)
def sigmaQ (s t : ℝ) (n : ℕ) := sigmaY s t n / √t

def qLaw (s t : ℝ) := Sample.law (sigmaQ s t)
def yLaw (s t : ℝ) := Sample.law (sigmaY s t)

instance qLaw_probability (s t : ℝ) : IsProbabilityMeasure (qLaw s t) := by
  unfold qLaw
  infer_instance

instance yLaw_probability (s t : ℝ) : IsProbabilityMeasure (yLaw s t) := by
  unfold yLaw
  infer_instance

variable {s t u r : ℝ}

theorem spread_pos (hs : 0 < s) (ht : 0 < t) (n : ℕ) : 0 < spread s t n :=
  sqrt_pos.2 (position_pos (freq_pos n) hs ht)

theorem spread_sq (s t : ℝ) (n : ℕ) : spread s t n ^ 2 = (scaled (freq n) s t).position :=
  Real.sq_sqrt (by unfold Step.position; positivity)

theorem sigmaY_pos (hs : 0 < s) (ht : 0 < t) (n : ℕ) : 0 < sigmaY s t n :=
  div_pos (spread_pos hs ht n) (sqrt_pos.2 (mul_pos two_pos (freq_pos n)))

theorem sigmaQ_pos (hs : 0 < s) (ht : 0 < t) (n : ℕ) : 0 < sigmaQ s t n :=
  div_pos (sigmaY_pos hs ht n) (sqrt_pos.2 ht)

theorem sigmaY_sq (s t : ℝ) (n : ℕ) :
    sigmaY s t n ^ 2 = (scaled (freq n) s t).position / (2*freq n) := by
  rw [sigmaY, div_pow, spread_sq, Real.sq_sqrt (mul_pos two_pos (freq_pos n)).le]

theorem sigmaQ_sq (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    sigmaQ s t n ^ 2 = (scaled (freq n) s t).position / (2*freq n*t) := by
  rw [sigmaQ, div_pow, sigmaY, div_pow, spread, Real.sq_sqrt (position_pos (freq_pos n) hs ht).le,
    Real.sq_sqrt (mul_pos two_pos (freq_pos n)).le, Real.sq_sqrt ht.le, div_div]

theorem q_power_limit (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) * sigmaQ s t n ^ 2) atTop (𝓝 (1/(2*t))) := by
  refine ((position_limit hs ht).div_const (2*t)).congr' (Eventually.of_forall fun n => ?_)
  change (scaled (freq n) s t).position / (2*t) = freq n * sigmaQ s t n ^ 2
  have hk := freq_pos n
  rw [sigmaQ_sq hs ht]
  field_simp

/-- Measurable from the unscaled positions alone, with no reference
time or final time argument. -/
def readTime (q : ℕ → ℝ) := 1 / (2 * Sample.estimate q)

theorem measurable_readTime : Measurable readTime :=
  measurable_const.div (Sample.measurable_estimate.const_mul 2)

theorem recovered (hs : 0 < s) (ht : 0 < t) : ∀ᵐ q ∂qLaw s t, readTime q = t := by
  refine (Sample.estimate_ae (q_power_limit hs ht)).mono fun q h => ?_
  rw [readTime,h]
  field_simp

theorem reading_law (hs : 0 < s) (ht : 0 < t) :
    (qLaw s t).map readTime = Measure.dirac t := by
  rw [Measure.map_congr (show readTime =ᵐ[qLaw s t] (fun _ => t) from recovered hs ht),
    Measure.map_const, measure_univ, one_smul]

theorem singular_q (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) (hne : t ≠ u) :
    qLaw s t ⟂ₘ qLaw r u := by
  apply Sample.singular (q_power_limit hs ht) (q_power_limit hr hu)
  intro e
  field_simp at e
  exact hne (by linarith)

theorem no_finite_reading (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (hne : t ≠ u) (F : Finset ℕ) (f : (↥F → ℝ) → ℝ)
    (h : ∀ᵐ x ∂Sample.marginal (sigmaQ s t) F, f x = t) :
    ¬ ∀ᵐ x ∂Sample.marginal (sigmaQ r u) F, f x = u :=
  fun h' => hne (Sample.finite_exact F
    (fun n _ => iff_of_false (sigmaQ_pos hs ht n).ne' (sigmaQ_pos hr hu n).ne') f h h')

#print axioms spread_sq
#print axioms sigmaY_sq
#print axioms sigmaQ_sq
#print axioms q_power_limit
#print axioms measurable_readTime
#print axioms recovered
#print axioms reading_law
#print axioms singular_q
#print axioms no_finite_reading

end ADM.Gowdy.UV
