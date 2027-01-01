import JetStatesSubstitute
import JetWardRestricted

/-! # The commuting representation extracted from a symmetric cyclic realization -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard Half HalfFock
open scoped InnerProductSpace
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1150000

variable {u : Interaction} {Λ : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Kinematic (J : Cyclic u Λ →ₗ[ℂ] E) : Prop where
  unit : ⟪J (cyclicUnit u Λ), J (cyclicUnit u Λ)⟫_ℂ = 1
  normal : ∀ f p q, ⟪J (Hcyc u Λ f p),J q⟫_ℂ = ⟪J p,J (Hcyc u Λ f q)⟫_ℂ
  spatial : ∀ X p q, ⟪J (Dcyc u Λ X p),J q⟫_ℂ = ⟪J p,J (Dcyc u Λ X q)⟫_ℂ

namespace Kinematic
variable {J : Cyclic u Λ →ₗ[ℂ] E} (h : Kinematic J)

private theorem section_exists (J : Cyclic u Λ →ₗ[ℂ] E) :
    ∃ r : E →ₗ[ℂ] Cyclic u Λ, ∀ p, J (r (J p)) = J p := by
  obtain ⟨s,hs⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  have ⟨r,hr⟩ := (LinearMap.range J).subtype.exists_leftInverse_of_injective
    (LinearMap.range J).ker_subtype
  refine ⟨s.comp r,fun p => ?_⟩
  have e : r (J p) = J.rangeRestrict p := LinearMap.congr_fun hr (J.rangeRestrict p)
  rw [LinearMap.comp_apply,e]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (J.rangeRestrict p))

private def lift (J : Cyclic u Λ →ₗ[ℂ] E) := (section_exists J).choose

private def action (J : Cyclic u Λ →ₗ[ℂ] E) (T : Module.End ℂ (Cyclic u Λ)) :=
  J.comp (T.comp (lift J))

private theorem act {T : Module.End ℂ (Cyclic u Λ)}
    (hs : ∀ p q, ⟪J (T p),J q⟫_ℂ = ⟪J p,J (T q)⟫_ℂ) (p : Cyclic u Λ) :
    action J T (J p) = J (T p) := by
  change J (T (lift J (J p))) = J (T p)
  have e : J (lift J (J p)) = J p := (section_exists J).choose_spec p
  have ht (q : Cyclic u Λ) :
      ⟪J (T (lift J (J p))),J q⟫_ℂ = ⟪J (T p),J q⟫_ℂ := by
    rw [hs,e,hs]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [inner_sub_right,inner_sub_left,inner_sub_left,ht,ht,sub_self,sub_self,sub_zero]

include h in
theorem core : Core u Λ J := core_of_symmetric u Λ J h.spatial h.normal

def model : Model E where
  A := fun f => action J (Hcyc u Λ f)
  unit := J (cyclicUnit u Λ)
  add f g x := by
    let q := lift J x
    have e : Hcyc u Λ (f+g) q = Hcyc u Λ f q + Hcyc u Λ g q :=
      Subtype.ext (LinearMap.congr_fun (halfH_add u Λ f g) q.val)
    change J (Hcyc u Λ (f+g) q) = J (Hcyc u Λ f q) + J (Hcyc u Λ g q)
    rw [e,map_add]
  scale c f x := by
    let q := lift J x
    have e : Hcyc u Λ (c • f) q = (c:ℂ) • Hcyc u Λ f q := by
      apply Subtype.ext
      change halfH u Λ (c • f) q.val = (c:ℂ) • halfH u Λ f q.val
      rw [halfH_smul,LinearMap.smul_apply]
      apply Subtype.ext
      funext z
      exact (Complex.coe_smul c ((halfH u Λ f q.val).val z)).symm
    change J (Hcyc u Λ (c • f) q) = (c:ℂ) • J (Hcyc u Λ f q)
    rw [e,map_smul]
  commute f g x := by
    let q := lift J x
    change action J (Hcyc u Λ f) (J (Hcyc u Λ g q)) =
      action J (Hcyc u Λ g) (J (Hcyc u Λ f q))
    rw [act (h.normal f),act (h.normal g),h.core.commute]

theorem action_normal (f : R) (p : Cyclic u Λ) :
    h.model.A f (J p) = J (Hcyc u Λ f p) := act (h.normal f) p

theorem preimage (X : Vec R) (p : P) : ∃ q : Cyclic u Λ,
    J q = h.model.apply p ∧ J (Dcyc u Λ X q) = h.model.apply (HalfFock.D X p) := by
  induction p using polys_induction with
  | constant z =>
    have e : Dcyc u Λ X (cyclicUnit u Λ) = 0 := Subtype.ext (HJ.D_seed X)
    exact ⟨z • cyclicUnit u Λ,by rw [map_smul,Model.apply_lit]; rfl,
      by rw [map_smul,e,smul_zero,map_zero,D_lit,map_zero]⟩
  | add p q ih ik =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ik
    exact ⟨a+b,by rw [map_add,map_add,ha,hb],by rw [map_add,map_add,ea,eb,map_add,map_add]⟩
  | step f p ih =>
    obtain ⟨q,hq,eq⟩ := ih
    have e : Dcyc u Λ X (Hcyc u Λ f q) =
        Complex.I • Hcyc u Λ (HalfFock.transport X f) q + Hcyc u Λ f (Dcyc u Λ X q) := by
      apply Subtype.ext
      have r := LinearMap.congr_fun (half_DH u Λ f X) q.val
      rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
        LinearMap.smul_apply,sub_eq_iff_eq_add] at r
      exact r
    refine ⟨Hcyc u Λ f q,by rw [Model.apply_field,← hq,h.action_normal],?_⟩
    rw [e,map_add,map_smul,D_mul,D_field,smul_mul_assoc,map_add,map_smul,
      Model.apply_field,Model.apply_field,← hq,← eq,h.action_normal,h.action_normal]

#print axioms core
#print axioms model
#print axioms action_normal
#print axioms preimage
end Kinematic
end ADM.Quantum.JetStates
