import GowdyUVEquivalence

/-!
# A clock invariant under the residual circle translations

A sine and cosine pair at each frequency removes dependence on the
spatial origin. The estimator factors through the Euclidean radii of
these pairs and is unchanged even by separate rotations of each pair.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Real MeasureTheory Filter ADM.Quantum.HJ
open scoped Topology
set_option maxHeartbeats 840000

abbrev Tower := ℕ → ℝ
abbrev Paired := Tower × Tower

def turn (θ : Tower) (z : Paired) : Paired :=
  (fun n => z.1 n * cos (θ n) + z.2 n * sin (θ n),
   fun n => z.2 n * cos (θ n) - z.1 n * sin (θ n))

def radii (z : Paired) : Tower := fun n => √(z.1 n ^ 2 + z.2 n ^ 2)
def harmonic (z : Paired) (n : ℕ) (x : ℝ) :=
  z.1 n * cos (freq n*x) + z.2 n * sin (freq n*x)

def readRadii (r : Tower) := 1 / Sample.estimate r
def pairReading (z : Paired) := readRadii (radii z)

theorem translation (z : Paired) (n : ℕ) (x δ : ℝ) :
    harmonic (turn (fun i => freq i*δ) z) n x = harmonic z n (x+δ) := by
  simp only [harmonic,turn,mul_add,cos_add,sin_add]
  ring

theorem radii_invariant (θ : Tower) (z : Paired) : radii (turn θ z) = radii z := by
  funext n
  simp only [radii,turn]
  congr 1
  linear_combination (z.1 n ^ 2 + z.2 n ^ 2) * Real.sin_sq_add_cos_sq (θ n)

theorem reading_invariant (θ : Tower) (z : Paired) : pairReading (turn θ z) = pairReading z := by
  rw [pairReading,radii_invariant,pairReading]

theorem measurable_radii : Measurable radii := by
  unfold radii
  fun_prop

theorem measurable_readRadii : Measurable readRadii :=
  measurable_const.div Sample.measurable_estimate

theorem radius_statistic (z : Paired) (N : ℕ) :
    Sample.statistic (radii z) N = Sample.statistic z.1 N + Sample.statistic z.2 N := by
  have e (n : ℕ) : radii z n ^ 2 = z.1 n ^ 2 + z.2 n ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [Sample.statistic,e,mul_add,Finset.sum_add_distrib,add_div]

def bothQ (s t : ℝ) := (qLaw s t).prod (qLaw s t)
def bothY (s t : ℝ) := (yLaw s t).prod (yLaw s t)
def radiusLaw (s t : ℝ) := (bothQ s t).map radii

variable {s t r u : ℝ}

theorem radial_limit (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ z ∂bothQ s t, Tendsto (Sample.statistic (radii z)) atTop (𝓝 (1/t)) := by
  have h := Sample.recover (q_power_limit hs ht)
  have hx : ∀ᵐ z ∂bothQ s t, Tendsto (Sample.statistic z.1) atTop (𝓝 (1/(2*t))) := by
    exact (Measure.quasiMeasurePreserving_fst (μ := qLaw s t) (ν := qLaw s t)).ae h
  have hy : ∀ᵐ z ∂bothQ s t, Tendsto (Sample.statistic z.2) atTop (𝓝 (1/(2*t))) := by
    exact (Measure.quasiMeasurePreserving_snd (μ := qLaw s t) (ν := qLaw s t)).ae h
  filter_upwards [hx,hy] with z h₁ h₂
  have e := h₁.add h₂
  rw [show 1/(2*t) + 1/(2*t) = 1/t by ring] at e
  exact e.congr' (Eventually.of_forall fun n => (radius_statistic z n).symm)

theorem pair_recovered (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ z ∂bothQ s t, pairReading z = t := by
  filter_upwards [radial_limit hs ht] with z hz
  rw [pairReading,readRadii,Sample.estimate_eq (L := 1/t) hz,one_div_one_div]

theorem radii_recovered (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ z ∂radiusLaw s t, readRadii z = t := by
  rw [radiusLaw,ae_map_iff measurable_radii.aemeasurable
    (measurableSet_eq_fun measurable_readRadii measurable_const)]
  exact pair_recovered hs ht

theorem radius_singular (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) (hne : t ≠ u) :
    radiusLaw s t ⟂ₘ radiusLaw r u := by
  refine ⟨{z | readRadii z = u}, measurableSet_eq_fun measurable_readRadii measurable_const, ?_,
    ae_iff.mp (radii_recovered hr hu)⟩
  refine measure_mono_null ?_ (ae_iff.mp (radii_recovered hs ht))
  intro z hy hz
  exact hne (hz.symm.trans hy)

theorem no_pair_scaled_reading {α : Type*} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (read : Paired → α) {a b : α}
    (h : ∀ᵐ y ∂bothY s t, read y = a) (g : ∀ᵐ y ∂bothY r u, read y = b) : a = b := by
  have e : bothY s t ≪ bothY r u := (y_ac hs ht hr hu).prod (y_ac hs ht hr hu)
  haveI : IsProbabilityMeasure (bothY s t) := by unfold bothY; infer_instance
  obtain ⟨_,h₁,h₂⟩ := (h.and (e.ae_le g)).exists
  exact h₁.symm.trans h₂

#print axioms translation
#print axioms radii_invariant
#print axioms reading_invariant
#print axioms radius_statistic
#print axioms radial_limit
#print axioms pair_recovered
#print axioms radii_recovered
#print axioms radius_singular
#print axioms no_pair_scaled_reading

end ADM.Gowdy.UV
