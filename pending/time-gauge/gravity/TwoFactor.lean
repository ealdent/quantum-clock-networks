import TwoChannel
import TwoBalance
import TwoTransport

/-! # The normal equations on the enlarged ADM algebra -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open HalfFock (P)
open Half (generator Low)
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable {u : Interaction} (r : Independent u) (c Λ : ℝ)
  {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem same_insert {a b : L} (ha : Admits u a) (hb : Admits u b) (e : ofLabel a = ofLabel b)
    (p : Test u) : Weight.insert ha p = Weight.insert hb p := by
  apply Subtype.ext
  rw [insert_val,insert_val,← waveMul_atom,← waveMul_atom,same_atom e]

theorem normal_form (p : Test u) :
    ∀ (J : Test u →ₗ[ℂ] E), Drops J → Balance J c → J p = J (geometric u (surface r c p)) := by
  refine Weight.induction (fun q => ∀ (J : Test u →ₗ[ℂ] E), Drops J → Balance J c →
    J q = J (geometric u (surface r c q))) ?_ ?_ ?_ ?_ p
  · intro J _ _
    rw [surface_start,geometric_one]
  · intro x y hx hy J h k
    rw [map_add,map_add,map_add,map_add,hx J h k,hy J h k]
  · intro d x hx J h k
    rw [map_smul,map_smul,map_smul,map_smul,hx J h k]
  · intro a ha x hx J h k
    rcases ha with (hl | ⟨f,e⟩) | (hl | ⟨f,e⟩)
    · rw [surface_low r c hl,h hl,map_zero,map_zero]
    · rw [same_insert _ (geometry u f) e,surface_geo r c _ rfl,geometric_field]
      exact hx _ (h.after _) (k.after _)
    · rw [surface_low r c hl,h hl,map_zero,map_zero]
    · rw [same_insert _ (matter u f) e,surface_matter r c _ rfl,map_smul,geometric_field,
        map_smul,k]
      exact congrArg ((c:ℂ) • ·) (hx _ (h.after (geometry u f)) (k.after _))

theorem normal_iff {J : Test u →ₗ[ℂ] E} (hd : Drops J) :
    Normal r Λ J ↔ ∀ p, J p = J (geometric u (surface r (-(2*Λ)) p)) := by
  refine ⟨fun hn p => normal_form r _ p J hd ((balance_iff r Λ hd).mp hn),?_⟩
  intro h f q
  rw [h,normal_zero,map_zero,map_zero]

theorem normal_factor {J : Test u →ₗ[ℂ] E} (hd : Drops J) (hn : Normal r Λ J) :
    (J.comp (geometric u)).comp (surface r (-(2*Λ))) = J :=
  LinearMap.ext fun p => ((normal_iff r Λ hd).mp hn p).symm

#print axioms same_insert
#print axioms normal_form
#print axioms normal_iff
#print axioms normal_factor
end ADM.Quantum.Two
