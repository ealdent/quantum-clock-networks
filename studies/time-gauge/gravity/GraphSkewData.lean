import GraphSkewBounds

/-! # The cross-component signal vanishes only at zero structure shift -/
noncomputable section
namespace ADM.GraphKinematics.Skew
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {d : D → Lp ℂ 2 μ}
    {P : Mode.Sector s d} {z a b c e : Ω → ℕ → ℂ}

variable {X C : Type} [TopologicalSpace X] [Fintype C] {W : X → Vec ℂ} {K : ℂ}

/-- The input contains unshifted individual Fourier rays and pointwise
first-variation data. There are no derivative assumptions on the measure. -/
structure Survey (s : Positions D (Lp ℂ 2 μ)) (d : D → Lp ℂ 2 μ) (C : Type) [Fintype C]
    (K : ℂ) (W : X → Vec ℂ) where
  factor : K ≠ 0
  continuous : Continuous W
  sector : Mode.Sector s d
  marks : Ω → ChartData X C
  good : ∀ᵐ x ∂μ, (marks x).Good
  rays : ∀ k p r, Rays sector (fun x => (marks x).phase k)
    (fun x => (marks x).value k p) (fun x => -(marks x).response W K k p)
    (fun x => (marks x).value k r) (fun x => (marks x).response W K k r)

namespace Survey
variable [IsProbabilityMeasure μ] (v : Survey s d C K W)

def tone (k : I) (p r : Entry) (x : Ω) :=
  response ((v.marks x).value k p) (-(v.marks x).response W K k p)
    ((v.marks x).value k r) ((v.marks x).response W K k r)

omit [IsProbabilityMeasure μ] in
theorem silent (k : I) (p : Entry) (x : Ω) : v.tone k p p x = 0 := by
  funext i
  simp only [tone,response,Pi.neg_apply,Pi.zero_apply]
  ring

theorem signal (ho : ∃ y, W y ≠ 0) :
    ∃ k p r m, p ≠ r ∧ ¬∀ᵐ x ∂μ, Marker.atoms (v.tone k p r x) ((v.marks x).phase k) m = 0 := by
  obtain ⟨y,hy⟩ := ho
  by_contra h
  push Not at h
  have hh (k : I) (p r : Entry) : ∀ᵐ x ∂μ, ∀ i, v.tone k p r x i = 0 := by
    by_cases hp : p = r
    · subst r
      exact Eventually.of_forall fun x i => congrFun (v.silent k p x) i
    filter_upwards [(v.rays k p r).limits,ae_all_iff.mpr (fun m => h k p r m hp)] with x hm he
    exact hm.amplitudes he
  have ha := ae_all_iff.mpr fun k => ae_all_iff.mpr fun p => ae_all_iff.mpr (hh k p)
  obtain ⟨x,hg,he⟩ := (v.good.and ha).exists
  exact hy ((v.marks x).detect hg v.continuous v.factor he y)

end Survey

#print axioms Survey.silent
#print axioms Survey.signal

end ADM.GraphKinematics.Skew
