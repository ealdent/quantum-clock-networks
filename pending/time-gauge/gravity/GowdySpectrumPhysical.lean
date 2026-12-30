import GowdySpectrumMoments
import GowdySpectrumSigned

/-!
# Measurement law on the physical Gowdy sector

All normalized physical states have a genuine Borel law. Its second
moment is finite precisely on the operator domain. Specializing to the
preparation vacuum recovers the earlier renormalized moment calculations.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

open scoped ENNReal Function

variable {s a t : ℝ}

def projector (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (S : Set ℝ) :=
  Coordinates.spectral (basis hs ha ht) (reading hs ha ht) S

def measurement (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x : fixed) : Measure ℝ :=
  Coordinates.law (basis hs ha ht) (reading hs ha ht) x

variable (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

theorem spectral_family :
    (∀ x : fixed, projector hs ha ht ∅ x = 0 ∧ projector hs ha ht Set.univ x = x) ∧
    (∀ S T : Set ℝ, ∀ x : fixed,
      projector hs ha ht S (projector hs ha ht T x) = projector hs ha ht (S ∩ T) x) ∧
    (∀ S : Set ℝ, ∀ x y : fixed, ⟪projector hs ha ht S x,y⟫_ℂ = ⟪x,projector hs ha ht S y⟫_ℂ) ∧
    (∀ S : ℕ → Set ℝ, Pairwise (Disjoint on S) → ∀ x : fixed,
      HasSum (fun n => projector hs ha ht (S n) x) (projector hs ha ht (⋃ n, S n) x)) := by
  exact ⟨fun x => ⟨Coordinates.band_empty _ x,Coordinates.band_univ _ x⟩,
    fun _ _ _ => Coordinates.band_inter _ _ _ _,fun _ _ _ => Coordinates.band_self _ _ _ _,
    fun S hd x => Coordinates.spectral_union _ _ S hd x⟩

theorem measurement_born (x : fixed) {S : Set ℝ} (hS : MeasurableSet S) :
    measurement hs ha ht x S = ENNReal.ofReal (‖projector hs ha ht S x‖^2) :=
  Coordinates.born _ _ x hS

theorem measurement_probability {x : fixed} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (measurement hs ha ht x) :=
  Coordinates.probability _ _ hx

theorem measurement_domain (x : fixed) :
    x ∈ (accumulated hs ha ht).metricMean.domain ↔
      Integrable (fun r : ℝ => r^2) (measurement hs ha ht x) :=
  (decomposition hs ha ht).square_domain x

theorem measurement_projected (S : Set ℝ) {x y : fixed}
    (h : (x,y) ∈ (accumulated hs ha ht).metricMean.graph) :
    (projector hs ha ht S x,projector hs ha ht S y) ∈ (accumulated hs ha ht).metricMean.graph :=
  (decomposition hs ha ht).projection_graph S h

theorem measurement_sharp (r : ℝ) (x : fixed) :
    (x,(r:ℂ) • x) ∈ (accumulated hs ha ht).metricMean.graph ↔ projector hs ha ht {r} x = x :=
  (decomposition hs ha ht).at_reading r x

theorem measurement_moments {x y : fixed} (h : (x,y) ∈ (accumulated hs ha ht).metricMean.graph) :
    Integrable (fun r : ℝ => r) (measurement hs ha ht x) ∧
    (∫ r, r ∂measurement hs ha ht x) = (⟪x,y⟫_ℂ).re ∧
    ∀ c : ℝ, Integrable (fun r : ℝ => (r-c)^2) (measurement hs ha ht x) ∧
      (∫ r, (r-c)^2 ∂measurement hs ha ht x) = ‖y-(c:ℂ) • x‖^2 := by
  have e := (decomposition hs ha ht).expectation h
  exact ⟨e.1,e.2,(decomposition hs ha ht).centered h⟩

theorem vacuum_statistics :
    let μ := measurement hs ha ht Physical.vacuum
    let m := 2 * meanChange s a t / Back.period
    IsProbabilityMeasure μ ∧ Integrable (fun r : ℝ => r) μ ∧
    (∫ r, r ∂μ) = m ∧ Integrable (fun r : ℝ => (r-m)^2) μ ∧
    (∫ r, (r-m)^2 ∂μ) = 4 * pairPower s a t / Back.period^2 := by
  let m := 2 * meanChange s a t / Back.period
  have em : (m:ℂ) = ⟪Physical.vacuum,gammaVacuum s a t⟫_ℂ := by
    rw [gamma_expectation,period_eq]
    unfold m
    push_cast
    rw [div_eq_mul_inv,mul_comm]
  have h := measurement_moments hs ha ht ((physical_observable hs ha ht).2.2.2.2.1)
  refine ⟨measurement_probability hs ha ht vacuum_unit,h.1,?_,(h.2.2 m).1,?_⟩
  · exact h.2.1.trans (by rw [←em,Complex.ofReal_re])
  · exact (h.2.2 m).2.trans (by rw [em,gamma_variance hs ha ht])

#print axioms spectral_family
#print axioms measurement_born
#print axioms measurement_domain
#print axioms measurement_projected
#print axioms measurement_sharp
#print axioms measurement_moments
#print axioms vacuum_statistics
end ADM.Gowdy.Operator.Spectrum
