import SlicePatchCompact

/-! # Local point fields are stationary when the numerical range misses one energy -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
open TopologicalSpace
attribute [local instance] cell_finite
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {F H : X → Op E} {a : X → ℝ} {t r e : ℝ} {A : Set ℝ}
  {G : Pair.Field E} {g : ℝ → X → Block E}

namespace PatchAt

/-- The conclusion is unaffected by a countable choice of event systems. -/
theorem stationary_countable [SeparableSpace E] {ι : Type*} [Countable ι]
    (hu : GroupLaw U) (hm : ¬ Attains U r e)
    (hw : ∀ u v : E, AEStronglyMeasurable (fun x => ⟪u,F x v⟫_ℂ) cell)
    (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (F x))
    (G : ι → Pair.Field E) (g : ι → ℝ → X → Block E)
    (hA : 0 < volume A) (hp : ∀ t ∈ A, ∃ i, PatchAt (G i) (g i) U F t) :
    ∀ᵐ x ∂cell, ∀ t : ℝ, Commute (F x) (U t) := by
  obtain ⟨i,hi⟩ := QuietSets.some_positive hA
    (fun i => {t | PatchAt (G i) (g i) U F t})
    (fun t ht => mem_iUnion.mpr (hp t ht))
  exact stationary hu hm hw hs hi (fun _ ht => ht)

/-- A single moving matrix element on a weakly continuous field forces
every real energy expectation to be attainable at every instant. -/
theorem unrestricted (hu : GroupLaw U)
    (hc : ∀ u v : E, ContinuousOn (fun x => ⟪u,F x v⟫_ℂ) slopeBox)
    (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (F x))
    (hA : 0 < volume A) (hp : ∀ t ∈ A, PatchAt G g U F t)
    {x : X} (hx : x ∈ slopeBox) (hmove : ¬ Commute (F x) (U t))
    (r e : ℝ) : Attains U r e := by
  by_contra hm
  exact hmove (pointwise hu hm hc hs hA hp x hx t)

variable {P : ℝ → X → Op E}

/-- Direct family version. Neither the local representative nor its
exceptional set has to be chosen measurably in time. -/
theorem stationary_on [SeparableSpace E] (hu : GroupLaw U) (hm : ¬ Attains U r e)
    (hw : ∀ u v : E, AEStronglyMeasurable (fun x => ⟪u,P 0 x v⟫_ℂ) cell)
    (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (P 0 x))
    (hA : 0 < volume A) (hb : ∀ t ∈ A, OnBox G g t)
    (hg : ∀ t ∈ A, ∃ f, GraphLaw f t G)
    (hl : ∀ t ∈ A, LocalRead (jointReads G g) t (P t))
    (he : ∀ t ∈ A, ∀ᵐ x ∂cell, P t x = U (-t) * P 0 x * U t) :
    ∀ᵐ x ∂cell, ∀ t : ℝ, Commute (P 0 x) (U t) :=
  stationary hu hm hw hs hA (G:=G) (g:=g)
    (fun t ht => ⟨hb t ht,hg t ht,P t,hl t ht,he t ht⟩)

omit [CompleteSpace E] in
/-- Stationarity for the given representatives follows a.e. separately
at each time at which covariance was required. -/
theorem fixed_ae (hu : GroupLaw U)
    (h : ∀ᵐ x ∂cell, ∀ t : ℝ, Commute (F x) (U t))
    (he : ∀ᵐ x ∂cell, H x = U (-t) * F x * U t) :
    H =ᵐ[cell] F := by
  filter_upwards [h,he] with x hx hh
  rw [hh,mul_assoc,(hx t).eq,← mul_assoc,← hu.add,neg_add_cancel,hu.zero,one_mul]

omit [CompleteSpace E] in
/-- If both chosen representatives are weakly continuous up to the boundary,
their equality holds throughout the cell. -/
theorem fixed_pointwise (hu : GroupLaw U)
    (h : ∀ᵐ x ∂cell, ∀ t : ℝ, Commute (F x) (U t))
    (he : ∀ᵐ x ∂cell, H x = U (-t) * F x * U t)
    (hc : ∀ u v : E, ContinuousOn (fun x => ⟪u,F x v⟫_ℂ) slopeBox)
    (hd : ∀ u v : E, ContinuousOn (fun x => ⟪u,H x v⟫_ℂ) slopeBox) :
    EqOn H F slopeBox := by
  intro x hx
  ext v
  apply ext_inner_left ℂ
  intro u
  have hy : (fun y => ⟪u,H y v⟫_ℂ) =ᵐ[cell] (fun y => ⟪u,F y v⟫_ℂ) :=
    (fixed_ae hu h he).mono fun _ e => congrArg (fun A : Op E => ⟪u,A v⟫_ℂ) e
  exact Measure.eqOn_of_ae_eq hy (hd u v) (hc u v) slopeBox_supported hx

/-- A concrete second weakly continuous representative must therefore
agree at every point of the closed cell, with no separability assumption. -/
theorem stationary_slice (hu : GroupLaw U) (hm : ¬ Attains U r e)
    (hc : ∀ u v : E, ContinuousOn (fun x => ⟪u,F x v⟫_ℂ) slopeBox)
    (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (F x))
    (hA : 0 < volume A) (hp : ∀ t ∈ A, PatchAt G g U F t)
    (hd : ∀ u v : E, ContinuousOn (fun x => ⟪u,H x v⟫_ℂ) slopeBox)
    (he : ∀ᵐ x ∂cell, H x = U (-t) * F x * U t) :
    EqOn H F slopeBox :=
  fixed_pointwise hu ((ae_restrict_mem (show MeasurableSet slopeBox from measurableSet_Icc)).mono
    (pointwise hu hm hc hs hA hp)) he hc hd

/-- Movement on a spatially non-null set suffices, with no spatial
continuity and no bound on the local norm profile. -/
theorem family_unrestricted [SeparableSpace E] (hu : GroupLaw U)
    (hw : ∀ u v : E, AEStronglyMeasurable (fun x => ⟪u,P 0 x v⟫_ℂ) cell)
    (hs : ∀ᵐ x ∂cell, IsSelfAdjoint (P 0 x))
    (hA : 0 < volume A) (hb : ∀ t ∈ A, OnBox G g t)
    (hg : ∀ t ∈ A, ∃ f, GraphLaw f t G)
    (hl : ∀ t ∈ A, LocalRead (jointReads G g) t (P t))
    (he : ∀ t ∈ A, ∀ᵐ x ∂cell, P t x = U (-t) * P 0 x * U t)
    (ht : t ∈ A) (hmove : ¬ P t =ᵐ[cell] P 0) (r e : ℝ) : Attains U r e := by
  by_contra hm
  exact hmove (fixed_ae hu (stationary_on hu hm hw hs hA hb hg hl he) (he t ht))

#print axioms stationary_countable
#print axioms unrestricted
#print axioms stationary_on
#print axioms fixed_ae
#print axioms fixed_pointwise
#print axioms stationary_slice
#print axioms family_unrestricted
end PatchAt
end ADM.Slice
