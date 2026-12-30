import GowdyTomographySamples

/-! # Two diagonal limits obstruct a uniform reading

Every fixed event of a finite binary experiment has continuous probability.
A uniform success bound thus constrains the limit experiment even when
the limiting area pairs themselves are excluded.
-/
noncomputable section
namespace ADM.Gowdy.Endpoints.Tomography
open Weyl (Time)
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000

variable {Ω : Type} [MeasurableSpace Ω] {P : Point → Measure Ω} [∀ z, IsProbabilityMeasure (P z)]
variable {K : Set Point} {x y : Point} {δ ρ R : ℝ} {read : Ω → ℝ × ℝ}

private def near (read : Ω → ℝ × ℝ) (x : Point) (R : ℝ) :=
  {ω | dist (logs x) (read ω) < R}

private theorem near_measurable (hr : Measurable read) (x : Point) (R : ℝ) :
    MeasurableSet (near read x R) :=
  measurableSet_lt (measurable_const.dist hr) measurable_const

private theorem limit_mass
    (hc : ∀ A, MeasurableSet A → Continuous (fun z => (P z).real A))
    (hr : Measurable read) (hx : x ∈ closure K) (hR : δ < R)
    (h : ∀ z ∈ K, (P z).real (failure read z δ) ≤ ρ) :
    1-ρ ≤ (P x).real (near read x R) := by
  let A := near read x R
  let C := {z | R-δ ≤ dist (logs x) (logs z)} ∪ {z | 1-ρ ≤ (P z).real A}
  have hC : IsClosed C :=
    (isClosed_le continuous_const (continuous_const.dist logs_continuous)).union
      (isClosed_le continuous_const (hc A (near_measurable hr x R)))
  have hk : K ⊆ C := by
    intro z hz
    rcases le_or_gt (R-δ) (dist (logs x) (logs z)) with he|he
    · exact Or.inl he
    have hu : A ∪ failure read z δ = univ := by
      refine eq_univ_of_forall fun ω => ?_
      by_cases hf : δ ≤ dist (logs z) (read ω)
      · exact Or.inr hf
      left
      change dist (logs x) (read ω) < R
      linarith [dist_triangle (logs x) (logs z) (read ω)]
    have hp := measureReal_union_le (μ := P z) A (failure read z δ)
    rw [hu,measureReal_univ_eq_one] at hp
    exact Or.inr (by change 1-ρ ≤ (P z).real A; linarith [h z hz])
  have hx' : x ∈ C := closure_minimal hk hC hx
  exact hx'.resolve_left (by simp [hR])

/-- Applies to any event-continuous experiment, including continuous
outcome spaces. If two distinct limit points have the same law,
simultaneous high-confidence recovery near both is impossible. -/
theorem collision_bound
    (hc : ∀ A, MeasurableSet A → Continuous (fun z => (P z).real A))
    (hr : Measurable read) (hx : x ∈ closure K) (hy : y ∈ closure K)
    (he : P x = P y) (hd : 2*δ < dist (logs x) (logs y))
    (h : ∀ z ∈ K, (P z).real (failure read z δ) ≤ ρ) : 1/2 ≤ ρ := by
  let r := dist (logs x) (logs y)/2
  have hR : δ < r := by unfold r; linarith
  have ha := limit_mass hc hr hx hR h
  have hb := limit_mass hc hr hy hR h
  rw [← he] at hb
  have hdis : Disjoint (near read x r) (near read y r) := by
    refine Set.disjoint_left.mpr fun ω h₁ h₂ => ?_
    change dist (logs x) (read ω) < dist (logs x) (logs y)/2 at h₁
    change dist (logs y) (read ω) < dist (logs x) (logs y)/2 at h₂
    linarith [dist_triangle_right (logs x) (logs y) (read ω)]
  have hu : (P x).real (near read x r ∪ near read y r) ≤ 1 := measureReal_le_one
  rw [measureReal_union hdis (near_measurable hr _ _)] at hu
  linarith

variable {s r : Time}

theorem diagonal_dist (s r : Time) : dist (logs (s,s)) (logs (r,r)) = |log s-log r| := by
  simp [logs,Prod.dist_eq,Real.dist_eq]

/-- All fixed finite lists, arbitrary real shear settings and any decoder.
In particular these may use unequal numbers of copies per setting. -/
theorem no_uniform {ι : Type} [Fintype ι]
    (hs : (s,s) ∈ closure K) (hr : (r,r) ∈ closure K)
    (hd : 2*δ < |log s-log r|) (hρ : ρ < 1/2)
    (d : ι → Setting) (read : (ι → Bool) → ℝ × ℝ) :
    ∃ z ∈ K, ρ < (experiment d z).real (failure read z δ) := by
  by_contra! h
  exact hρ.not_ge (collision_bound (fun A _ => event_continuous d A)
    (measurable_of_countable read) hs hr (experiment_diagonal d s r)
    ((diagonal_dist s r).symm ▸ hd) h)

/-- The same obstruction applies to a fixed physical preparation and
any fixed POVM whose events have bounded operator representatives. -/
theorem physical_bound (ψ : Physical.fixed)
    (born : ∀ A, MeasurableSet A → ∃ F : Physical.fixed →L[ℂ] Physical.fixed,
      ∀ z : Point, (P z).real A =
        Binary.prob F.toLinearMap (Physical.evolve z.1 z.2 ψ))
    (hread : Measurable read) (hs : (s,s) ∈ closure K) (hr : (r,r) ∈ closure K)
    (hd : 2*δ < |log s-log r|)
    (h : ∀ z ∈ K, (P z).real (failure read z δ) ≤ ρ) : 1/2 ≤ ρ := by
  refine collision_bound ?_ hread hs hr ?_ ((diagonal_dist s r).symm ▸ hd) h
  · intro A hA
    obtain ⟨F,hF⟩ := born A hA
    have h₀ : Continuous (fun z : Point => (z.1,z.2,ψ)) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    have hc := Physical.evolve_joint.comp h₀
    have hh := Complex.continuous_re.comp (hc.inner (F.continuous.comp hc))
    simp_rw [hF]
    simpa only [Function.comp_def,Binary.prob,ContinuousLinearMap.coe_coe] using hh
  · refine Measure.ext fun A hA => ?_
    obtain ⟨F,hF⟩ := born A hA
    rw [← ofReal_measureReal (measure_ne_top (P (s,s)) A),
      ← ofReal_measureReal (measure_ne_top (P (r,r)) A)]
    simp only [hF,Physical.evolve_self]

#print axioms physical_bound
#print axioms collision_bound
#print axioms diagonal_dist
#print axioms no_uniform
end ADM.Gowdy.Endpoints.Tomography
