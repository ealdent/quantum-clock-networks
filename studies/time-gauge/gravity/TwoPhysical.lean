import TwoStructure
import TwoFactor
import HalfMoments

/-! # All joint amplitudes factor uniquely through the variance polynomial -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open HalfFock (P)
open HalfFock.Variance Polynomial
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable {u : Interaction} (r : Independent u) (Λ : ℝ)

def physical : Test u →ₗ[ℂ] ℂ[X] := poly.comp (surface r (-(2*Λ)))

theorem physical_at (p : Test u) : physical r Λ p = poly (surface r (-(2*Λ)) p) := rfl

theorem physical_geo (p : P) : physical r Λ (geometric u p) = poly p := by
  rw [physical_at,geometric_right]

theorem physical_mat (h : Λ ≠ 0) (p : P) :
    physical r Λ (calibrated u (-(2*Λ)) p) = poly p := by
  rw [physical_at,calibrated_right r _ (by exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero h))]

theorem physical_unit : physical r Λ (start _) = 1 := by
  rw [physical_at,surface_start,poly_one]

theorem physical_surj : Function.Surjective (physical r Λ) := by
  intro p
  exact ⟨geometric u (HalfFock.Moments.unitLift p),by rw [physical_geo,HalfFock.Moments.poly_unitLift]⟩

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def Spatial (J : Test u →ₗ[ℂ] E) := ∀ X p, J (spatialOp r X p) = 0

def Joint (J : Test u →ₗ[ℂ] E) := Normal r Λ J ∧ Spatial r J

theorem physical_joint : Joint r Λ (physical r Λ) := by
  constructor
  · intro f q
    rw [physical_at,normal_zero,map_zero]
  · intro X q
    rw [physical_at,spatial_at,poly_D]

theorem physical_structure (N M : R) (p : Test u) :
    physical r Λ (structureOp r N M p) = 0 := by
  rw [physical_at,structure_zero,map_zero]

variable {J : Test u →ₗ[ℂ] E}

theorem spatial_drops (hs : Spatial r J) : Drops J := by
  intro a ha q
  by_contra hn
  obtain ⟨F,hF,_⟩ := Submodule.exists_le_ker_of_notMem
    (K := ℂ) (V := E) (p := ⊥) (v := J (Weight.insert (low u ha) q)) hn
  apply hF
  apply spatial_null r (F.comp J) _ ha q
  intro X p t
  simp only [LinearMap.comp_apply,hs X p,hs X t,map_zero,inner_zero_left,inner_zero_right]

theorem from_spatial (h : Joint r Λ J) :
    ∀ Y q, J (geometric u (HalfFock.D Y q)) = 0 := by
  intro Y q
  have e := h.2 Y (geometric u q)
  rw [(normal_iff r Λ (spatial_drops r h.2)).mp h.1,spatial_at,geometric_right] at e
  exact e

theorem joint_factor (h : Joint r Λ J) : ∃! F : ℂ[X] →ₗ[ℂ] E, F.comp (physical r Λ) = J := by
  obtain ⟨F,hF,_⟩ := HalfFock.Moments.factor_map (J.comp (geometric u)) (from_spatial r Λ h)
  have e : F.comp (physical r Λ) = J := by
    rw [physical,← LinearMap.comp_assoc,hF,normal_factor r Λ (spatial_drops r h.2) h.1]
  refine ⟨F,e,?_⟩
  intro G hg
  apply LinearMap.ext
  intro q
  obtain ⟨p,rfl⟩ := physical_surj r Λ q
  exact LinearMap.congr_fun (hg.trans e.symm) p

theorem joint_iff : Joint r Λ J ↔ ∃ F : ℂ[X] →ₗ[ℂ] E, F.comp (physical r Λ) = J := by
  refine ⟨fun h => (joint_factor r Λ h).exists,?_⟩
  rintro ⟨F,rfl⟩
  constructor
  · intro N q
    rw [LinearMap.comp_apply,(physical_joint r Λ).1,map_zero]
  · intro X q
    rw [LinearMap.comp_apply,(physical_joint r Λ).2,map_zero]

#print axioms physical_geo
#print axioms physical_mat
#print axioms physical_surj
#print axioms physical_joint
#print axioms physical_structure
#print axioms spatial_drops
#print axioms from_spatial
#print axioms joint_factor
#print axioms joint_iff
end ADM.Quantum.Two
