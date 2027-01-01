import ADMStructureFunction

/-!
# Precisely which pairs of lapses give a genuine structure function?

If the normal-normal shift vanishes on the domain, its projected
configuration velocity vanishes by the linear probes. Keep the spatial
metric flat and choose the scalar successively to be sine and cosine
of each coordinate. The two scalar responses recover each component
of the lapse one-form, including constant translations invisible to
the Lie derivative of a flat metric.
-/

noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

private theorem zero_of_velocity (s : region.calculus.Shift) (h : ∀ z, s.X z = 0) :
    Calculus.D s = 0 := by
  have he (z : Q) (p : Poly L) :
      Poly.ev (region.calculus.value z) (Poly.delta s.S p) = 0 := by
    rw [region.calculus.delta_value z _ _ (s.value z), h, map_zero]
  apply LinearMap.ext
  intro p
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  rw [Calculus.D_wave]
  change -Complex.I * Domain.amp region.calculus.value _ _ z = 0
  simp only [Domain.amp, he, Complex.ofReal_zero, mul_zero, add_zero]

private theorem deform_velocity_zero {N M : R} (h : S N M = 0) (z : Q) :
    (deform N M).X z = 0 := by
  have hp : project region.flip ((deform N M).X z) = 0 := by
    by_contra hn
    let Y := metric.metricShift (region.constant N) (region.constant M)
    exact region.D_ne_zero (pack (Symbol.v metric scalar Y)) z hn h
  rw [deform_X, project_pack _ (Symbol.v_sym _ _ _)] at hp
  rw [deform_X, hp]

theorem flat_metricShift (N M f : R) :
    (g (flat f)).metricShift N M = Metric.wedge chart N M := by
  have b := (g (flat f)).inverse
  rw [flat_q, act_delta] at b
  rw [Metric.metricShift, b]
  funext i
  simp [applyVec, delta, ite_mul]

private theorem circle_zero {A : Type} [CommRing A] (x a b : A) (hc : a ^ 2 + b ^ 2 = 1)
    (ha : x * (-a) = 0) (hb : x * b = 0) : x = 0 := by
  linear_combination -a * ha + b * hb - x * hc

/-- The scalar test at all flat configurations separates smooth shifts. -/
theorem dir_separates (Y : Vec R) (h : ∀ f, chart.dir Y f = 0) : Y = 0 := by
  funext i
  apply circle_zero (Y i) (sn i) (cs i) (circle i)
  · simpa only [Electric.Chart.dir, d_cs, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using h (cs i)
  · simpa only [Electric.Chart.dir, d_sn, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using h (sn i)

/-- Exact obstruction for arbitrary lapses, with no nonvanishing
or global ratio hypothesis on either of them. -/
theorem S_zero_iff (N M : R) : S N M = 0 ↔ Metric.wedge chart N M = 0 := by
  constructor
  · intro h
    apply dir_separates
    intro f
    have e := deform_velocity_zero h (flat f)
    rw [deform_X, flat_metricShift, flat_phi] at e
    exact congrFun e none
  · intro h
    apply zero_of_velocity (deform N M)
    intro z
    rw [deform_X, Metric.metricShift, h]
    funext k
    rcases k with _ | ⟨i,j⟩ <;> simp [pack, Symbol.v, applyVec, Electric.Chart.dir, lie]

theorem S_generated_iff (N M : R) : S N M ∈ prescribed ↔ Metric.wedge chart N M = 0 :=
  (S_prescribed_iff N M).trans (S_zero_iff N M)

private theorem imaginary_zero {A : Type} [AddCommGroup A] [Module ℂ A] (x : A) :
    Complex.I • x = 0 ↔ x = 0 :=
  ⟨fun h => (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero, fun h => by rw [h, smul_zero]⟩

theorem HH_zero_iff (u : Interaction) (Λ : ℝ) (N M : R) :
    H u Λ N * H u Λ M - H u Λ M * H u Λ N = 0 ↔ Metric.wedge chart N M = 0 := by
  rw [HH]
  exact (imaginary_zero (S N M)).trans (S_zero_iff N M)

#print axioms flat_metricShift
#print axioms dir_separates
#print axioms S_zero_iff
#print axioms S_generated_iff
#print axioms HH_zero_iff
end ADM.Quantum
