import OscillatorApprox
import ExpandingCore

/-! # Exact agreement of the finite joint tests and the Einstein leading residual -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Filter
open scoped Topology InnerProductSpace
open HalfFock (P embed Space)
open HalfFock.Oscillator (generator)
open HalfFock.Oscillator.Profile (Positive Solution)
open HalfFock.Oscillator.Approx
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


variable {m c : ℝ} {v w : Wave} {F G : R → P}

theorem Cylinder.section_mem (h : Cylinder m v F) : Section F := by
  induction h with
  | simple a p => exact .atom a p
  | add _ _ ih ik => exact .add ih ik

theorem cylinder_of_section (m : ℝ) (h : Section F) : ∃ v : Wave, Cylinder m v F := by
  induction h with
  | atom a p => exact ⟨_,.simple a p⟩
  | add _ _ ih ik =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := ik
    exact ⟨v+w,hv.add hw⟩

theorem cylinder_iff_section (m : ℝ) (F : R → P) :
    (∃ v : Wave, Cylinder m v F) ↔ Section F :=
  ⟨fun ⟨_,h⟩ => h.section_mem,cylinder_of_section m⟩

/-- The represented polynomial is unique as a wave. There is no auxiliary
choice of an extension to other values of the ADM configuration. -/
theorem cylinder_unique (m : ℝ) (h : Section F) : ∃! v : Wave, Cylinder m v F := by
  obtain ⟨v,hv⟩ := cylinder_of_section m h
  refine ⟨v,hv,fun w hw => ?_⟩
  exact Subtype.ext (funext fun z => (hw.represents z).trans (hv.represents z).symm)

/-- The clock speed is rateH c. A direct derivative identity identifies the
full residual at every positive profile, with no division by this speed. -/
theorem Cylinder.normal_residual (h : Cylinder m v F) (hm : 0 < m) (c : ℝ) (r : R) :
    ∃ G : R → P, Represents m (limitNormal c m r v) G ∧
      ∀ σ, Positive σ → embed (G σ) = residual m (rateH c) F σ r := by
  obtain ⟨G,g,d⟩ := h.normal hm c r
  refine ⟨G,g,fun σ hs => ?_⟩
  have a := (h.section_mem.has_deriv σ r).const_smul (-Complex.I * (rateH c:ℂ))
  exact sub_eq_iff_eq_add.mp ((d σ hs).unique a)

theorem Cylinder.residual_eq (h : Cylinder m v F) (hm : 0 < m) {r σ : R}
    (g : Represents m (limitNormal c m r v) G) (hs : Positive σ) :
    embed (G σ) = residual m (rateH c) F σ r := by
  obtain ⟨A,a,b⟩ := h.normal_residual hm c r
  exact ((g.equivalence hm a).mp rfl σ hs).trans (b σ hs)

/-- The corresponding comparison for the spatial action keeps all
additional degrees of freedom fixed. -/
theorem Cylinder.spatial_residual (h : Cylinder m v F) (X : Vec R) :
    ∃ G : R → P, Represents m (D X v) G ∧
      ∀ σ, Positive σ → embed (G σ) =
        (-Complex.I) • derivative F σ (HalfFock.transport X σ) + embed (HalfFock.D X (F σ)) := by
  obtain ⟨G,g,d⟩ := h.spatial X
  refine ⟨G,g,fun σ hs => ?_⟩
  have a := (h.section_mem.has_deriv σ (HalfFock.transport X σ)).const_smul (-Complex.I)
  exact sub_eq_iff_eq_add.mp ((d σ hs).unique a)

#print axioms cylinder_iff_section
#print axioms cylinder_unique
#print axioms Cylinder.normal_residual
#print axioms Cylinder.residual_eq
#print axioms Cylinder.spatial_residual
end ADM.Quantum.Response
