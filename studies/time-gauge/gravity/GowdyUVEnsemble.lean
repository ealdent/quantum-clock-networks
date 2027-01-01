import GowdyUVLaw

/-!
# Exact propagation of an independent circular Gaussian ensemble

Two independent Gaussian coordinates per oscillator reproduce the
single-time position marginals through exact classical evolution.
The construction does not postulate simultaneous measurements of
the two conjugate quantum quadratures.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Real MeasureTheory ProbabilityTheory ADM.Quantum.HJ
open scoped NNReal
set_option maxHeartbeats 850000

def pairNoise : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

instance pairNoise_probability : IsProbabilityMeasure pairNoise := by
  unfold pairNoise
  infer_instance

def ensemble := Measure.infinitePi (fun _ : ℕ => pairNoise)

instance ensemble_probability : IsProbabilityMeasure ensemble := by
  unfold ensemble
  infer_instance

theorem pair_projection (a b : ℝ) :
    pairNoise.map (fun p => a*p.1 + b*p.2) =
      gaussianReal 0 ⟨a^2 + b^2, add_nonneg (sq_nonneg _) (sq_nonneg _)⟩ := by
  have h : ((gaussianReal 0 1).map (a * ·)) ∗ ((gaussianReal 0 1).map (b * ·)) =
      gaussianReal 0 ⟨a^2 + b^2, add_nonneg (sq_nonneg _) (sq_nonneg _)⟩ := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, mul_zero, mul_one,
      mul_one, gaussianReal_conv_gaussianReal, zero_add]
    rfl
  rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h

def sampledMode (s : ℝ) (n : ℕ) (p : ℝ × ℝ) : Mode (freq n) :=
  launch (freq n) s (p.1/√(2*freq n)) (p.2/√(2*freq n))

def observeY (s t : ℝ) (ω : ℕ → ℝ × ℝ) (n : ℕ) := y (sampledMode s n (ω n)) t
def observeQ (s t : ℝ) (ω : ℕ → ℝ × ℝ) (n : ℕ) := (sampledMode s n (ω n)).q t

variable {s t : ℝ}

theorem y_projection (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    (fun p => y (sampledMode s n p) t) = (fun p =>
      (scaled (freq n) s t).a / √(2*freq n) * p.1 +
      (scaled (freq n) s t).b / √(2*freq n) * p.2) := by
  funext p
  rw [sampledMode, (scaled_transfer (freq_pos n) hs ht _ _).1, Step.top]
  ring

theorem y_marginal (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    pairNoise.map (fun p => y (sampledMode s n p) t) =
    gaussianReal 0 ⟨sigmaY s t n ^ 2,sq_nonneg _⟩ := by
  rw [y_projection hs ht n, pair_projection]
  congr 1
  apply Subtype.ext
  dsimp only
  rw [sigmaY_sq, Step.position, div_pow, div_pow, Real.sq_sqrt (mul_pos two_pos (freq_pos n)).le,
    add_div]

theorem observeY_measurable (hs : 0 < s) (ht : 0 < t) : Measurable (observeY s t) := by
  apply measurable_pi_lambda
  intro n
  have h : Measurable (fun p => y (sampledMode s n p) t) := by
    rw [y_projection hs ht n]
    fun_prop
  exact h.comp (measurable_pi_apply n)

theorem y_pushforward (hs : 0 < s) (ht : 0 < t) : ensemble.map (observeY s t) = yLaw s t := by
  have h (n : ℕ) : Measurable (fun p => y (sampledMode s n p) t) := by
    rw [y_projection hs ht n]
    fun_prop
  unfold yLaw ensemble observeY
  rw [Sample.law_product,Measure.infinitePi_map_pi _ h]
  congr 1
  exact funext (y_marginal hs ht)

theorem observeQ_eq (s : ℝ) (ht : 0 < t) :
    observeQ s t = Sample.scale (fun _ => 1/√t) ∘ observeY s t := by
  funext ω n
  simp only [observeQ,observeY,Sample.scale,Function.comp_apply,y]
  field_simp

theorem scale_law (a b : ℕ → ℝ) :
    (Sample.law b).map (Sample.scale a) = Sample.law (fun n => a n * b n) := by
  rw [Sample.law, Sample.law, Measure.map_map (Sample.measurable_scale _) (Sample.measurable_scale _)]
  congr 1
  funext ω n
  simp only [Function.comp_apply,Sample.scale,mul_assoc]

theorem q_pushforward (hs : 0 < s) (ht : 0 < t) : ensemble.map (observeQ s t) = qLaw s t := by
  rw [observeQ_eq s ht, ← Measure.map_map (Sample.measurable_scale _) (observeY_measurable hs ht),
    y_pushforward hs ht, yLaw, scale_law, qLaw]
  exact congrArg Sample.law (funext fun n => by unfold sigmaQ; ring)

theorem recovered_ensemble (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ ω ∂ensemble, readTime (observeQ s t ω) = t := by
  have hm : Measurable (observeQ s t) := by
    rw [observeQ_eq s ht]
    exact (Sample.measurable_scale _).comp (observeY_measurable hs ht)
  have e := recovered hs ht
  rw [← q_pushforward hs ht] at e
  exact ae_of_ae_map hm.aemeasurable e

#print axioms pair_projection
#print axioms y_projection
#print axioms y_marginal
#print axioms y_pushforward
#print axioms q_pushforward
#print axioms recovered_ensemble

end ADM.Gowdy.UV
