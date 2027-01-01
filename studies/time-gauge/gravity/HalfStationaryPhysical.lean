import HalfStationarySpatial
import HalfMoments

/-! # Exact factorization of the joint equations through variance polynomials -/
noncomputable section
namespace ADM.Quantum.Stationary
open TorusSpace Wheeler HJ Weight Polynomial
open Half (shiftBy)
open HalfFock (P)
open HalfFock.Variance
open scoped InnerProductSpace
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable (u : Interaction) (r : Critical u) (N M : R)

theorem restricted_HH (p : Test u) :
    (normalOp u N (normalOp u M p) - normalOp u M (normalOp u N p)).val =
      Complex.I • Calculus.D (shiftBy metric.w N M) p.val :=
  LinearMap.congr_fun (Half.half_HH u 0 N M) p.val

theorem structure_mem (p : Wave) (hp : p ∈ domain (Admits u)) :
    Calculus.D (shiftBy metric.w N M) p ∈ domain (Admits u) := by
  have h := (normalOp u N (normalOp u M ⟨p,hp⟩) - normalOp u M (normalOp u N ⟨p,hp⟩)).property
  rw [restricted_HH] at h
  have e := (domain _).smul_mem Complex.I⁻¹ h
  rwa [inv_smul_smul₀ Complex.I_ne_zero] at e

def structureOp (N M : R) : Module.End ℂ (Test u) :=
  (Calculus.D (shiftBy metric.w N M)).restrict (p := domain (Admits u)) (structure_mem u N M)

theorem bracket (p : Test u) :
    normalOp u N (normalOp u M p) - normalOp u M (normalOp u N p) =
      Complex.I • structureOp u N M p := Subtype.ext (restricted_HH u N M p)

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem Normal.structure_zero {u : Interaction} {J : Test u →ₗ[ℂ] E} (h : Normal J)
    (N M : R) (p : Test u) : J (structureOp u N M p) = 0 := by
  have e := congrArg J (bracket u N M p)
  erw [map_sub J,map_smul,h N,h M,sub_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left Complex.I_ne_zero

theorem structure_zero (p : Test u) : surface u r (structureOp u N M p) = 0 :=
  Normal.structure_zero (normal_zero u r) N M p

def physical : Test u →ₗ[ℂ] ℂ[X] := poly.comp (surface u r)

theorem physical_at (p : Test u) : physical u r p = poly (surface u r p) := rfl

theorem physical_scalar (p : P) : physical u r (scalarSection u p) = poly p := by
  rw [physical_at,scalar_right]

theorem physical_unit : physical u r (start _) = 1 := by
  rw [physical_at,surface_start,poly_one]

theorem physical_surj : Function.Surjective (physical u r) := by
  intro p
  exact ⟨scalarSection u (HalfFock.Moments.unitLift p),
    by rw [physical_scalar,HalfFock.Moments.poly_unitLift]⟩

def Spatial (J : Test u →ₗ[ℂ] E) := ∀ X p, J (spatialOp u r X p) = 0

def Joint (J : Test u →ₗ[ℂ] E) := Normal J ∧ Spatial u r J

theorem physical_joint : Joint u r (physical u r) := by
  constructor
  · intro f q
    rw [physical_at,normal_zero,map_zero]
  · intro X q
    rw [physical_at,spatial_at,poly_D]

theorem physical_structure (p : Test u) : physical u r (structureOp u N M p) = 0 :=
  (physical_joint u r).1.structure_zero N M p

variable {J : Test u →ₗ[ℂ] E}

theorem spatial_drops (hs : Spatial u r J) : Drops J := by
  intro a ha q
  by_contra hn
  obtain ⟨F,hF,_⟩ := Submodule.exists_le_ker_of_notMem
    (K := ℂ) (V := E) (p := ⊥) (v := J (Weight.insert (low u ha) q)) hn
  apply hF
  have h : Drops (F.comp J) := by
    apply spatial_null u r
    intro X p t
    simp only [LinearMap.comp_apply,hs X p,hs X t,map_zero,inner_zero_left,inner_zero_right]
  exact h ha q

theorem from_spatial (h : Joint u r J) :
    ∀ Y q, J (scalarSection u (HalfFock.D Y q)) = 0 := by
  intro Y q
  have e := h.2 Y (scalarSection u q)
  rw [(normal_iff u r (spatial_drops u r h.2)).mp h.1,spatial_at,scalar_right] at e
  exact e

theorem joint_factor (h : Joint u r J) : ∃! F : ℂ[X] →ₗ[ℂ] E, F.comp (physical u r) = J := by
  obtain ⟨F,hF,_⟩ := HalfFock.Moments.factor_map (J.comp (scalarSection u)) (from_spatial u r h)
  have e : F.comp (physical u r) = J := by
    rw [physical,← LinearMap.comp_assoc,hF,normal_factor u r (spatial_drops u r h.2) h.1]
  refine ⟨F,e,?_⟩
  intro G hg
  apply LinearMap.ext
  intro q
  obtain ⟨p,rfl⟩ := physical_surj u r q
  exact LinearMap.congr_fun (hg.trans e.symm) p

theorem joint_iff : Joint u r J ↔ ∃ F : ℂ[X] →ₗ[ℂ] E, F.comp (physical u r) = J := by
  refine ⟨fun h => (joint_factor u r h).exists,?_⟩
  rintro ⟨F,rfl⟩
  constructor
  · intro N q
    rw [LinearMap.comp_apply,(physical_joint u r).1,map_zero]
  · intro X q
    rw [LinearMap.comp_apply,(physical_joint u r).2,map_zero]

#print axioms bracket
#print axioms Normal.structure_zero
#print axioms physical_surj
#print axioms physical_joint
#print axioms physical_structure
#print axioms spatial_drops
#print axioms from_spatial
#print axioms joint_factor
#print axioms joint_iff
end ADM.Quantum.Stationary
