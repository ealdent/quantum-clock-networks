import TorusOsgoodLimit

/-! # Positive, possibly subnormalized ensembles and logarithmic Jensen
The tangent intercept is nonnegative, so mass missing from a subnormalized
packet costs nothing. The proof includes the case of zero expected energy. -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

set_option maxHeartbeats 490000

structure Law (Ω : Type*) [MeasurableSpace Ω] where
  base : Measure Ω
  weight : Ω → ℝ
  nonneg : ∀ z, 0 ≤ weight z
  finite : Integrable weight base
  mass : (∫ z, weight z ∂base) ≤ 1

variable {Ω : Type*} [MeasurableSpace Ω]
variable {F G : Ω → ℝ} {a b : ℝ} (P : Law Ω)

def probability (μ : Measure Ω) [IsProbabilityMeasure μ] : Law Ω where
  base := μ
  weight _ := 1
  nonneg _ := zero_le_one
  finite := integrable_const _
  mass := by simp

def Law.mean (F : Ω → ℝ) := ∫ z, F z * P.weight z ∂P.base

def Law.Admissible (F : Ω → ℝ) : Prop := Integrable (fun z => F z * P.weight z) P.base

theorem probability_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ) :
    (probability μ).mean F = ∫ z, F z ∂μ := by simp [Law.mean,probability]

theorem Law.bounded (hm : Measurable F) (hb : ∀ z, |F z| ≤ b) : P.Admissible F :=
  P.finite.bdd_mul hm.aestronglyMeasurable ⟨b,fun z => by rw [Real.norm_eq_abs]; exact hb z⟩

theorem Law.positive (h : ∀ z, 0 ≤ F z) : 0 ≤ P.mean F :=
  integral_nonneg fun z => mul_nonneg (h z) (P.nonneg z)

theorem Law.affine (hf : P.Admissible F) (hg : P.Admissible G)
    (hb : 0 ≤ b) (h : ∀ z, |G z| ≤ a * F z + b) :
    |P.mean G| ≤ a * P.mean F + b := by
  have e : Integrable (fun z => a*(F z * P.weight z) + b*P.weight z) P.base :=
    ((show Integrable _ P.base from hf).const_mul a).add (P.finite.const_mul b)
  unfold Law.mean
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (show Integrable _ P.base from hg).abs e ?_).trans ?_)
  · intro z
    dsimp only
    rw [abs_mul,abs_of_nonneg (P.nonneg z),← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (h z) (P.nonneg z)
  rw [integral_add ((show Integrable _ P.base from hf).const_mul a) (P.finite.const_mul b),
    integral_const_mul,integral_const_mul]
  exact add_le_add_left (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left P.mass hb) _

theorem Law.jensen (hD : 0 < D) (hc : 0 ≤ C) (hf : P.Admissible F) (hg : P.Admissible G)
    (hn : ∀ z, 0 ≤ F z) (h : ∀ z, |G z| ≤ C * phi D (F z)) :
    |P.mean G| ≤ C * phi D (P.mean F) := by
  have e (a : ℝ) (ha : 0 < a) :
      |P.mean G| ≤ C*(log (D/a)-1)*P.mean F + C*a := by
    apply P.affine hf hg (mul_nonneg hc ha.le)
    intro z
    refine (h z).trans ?_
    rw [mul_assoc C,← mul_add]
    exact mul_le_mul_of_nonneg_left (tangent hD (hn z) ha) hc
  rcases (P.positive hn).eq_or_lt with he|he
  · rw [← he,phi_zero,mul_zero]
    have et : Tendsto (fun a : ℝ => C*a) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_id : Tendsto (fun a : ℝ => a) (𝓝 0) (𝓝 0)).mono_left
          (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).const_mul C
    refine ge_of_tendsto et ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    simpa only [← he,mul_zero,zero_add] using e a ha
  exact (e _ he).trans_eq (by unfold phi; ring)

/-- Ordinary Jensen for the concave logarithmic modulus. -/
theorem Law.phi_jensen (hD : 0 < D) (hf : P.Admissible F)
    (hg : P.Admissible (fun z => phi D (F z)))
    (hn : ∀ z, 0 ≤ F z) (hb : ∀ z, F z ≤ D) :
    P.mean (fun z => phi D (F z)) ≤ phi D (P.mean F) := by
  have h (z) : 0 ≤ phi D (F z) := by
    rcases (hn z).eq_or_lt with e|e
    · rw [← e,phi_zero]
    exact mul_nonneg e.le (Real.log_nonneg ((one_le_div e).mpr (hb z)))
  have e := P.jensen hD zero_le_one hf hg hn (fun z => by rw [abs_of_nonneg (h z),one_mul])
  exact (le_abs_self _).trans (by simpa only [one_mul] using e)

#print axioms Law.affine
#print axioms Law.jensen
#print axioms Law.phi_jensen
end ADM.Quantum.Osgood
