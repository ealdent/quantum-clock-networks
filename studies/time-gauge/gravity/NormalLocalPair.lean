import NormalAct
import AlgebraicForms

/-! # A local canonical translation has no adjoint pairing on integrated polynomial waves -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ
open scoped InnerProductSpace
open Algebraic
open scoped ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

abbrev Pairing := Wave →ₛₗ[starRingEnd ℂ] Wave →ₗ[ℂ] ℂ

def Paired (F : Pairing) (A : Op Wave) : Prop := ∀ p q, F (A p) q = F p (A q)

theorem Paired.move {F : Pairing} {A B : Op Wave} (a : Paired F A) (b : Paired F B) :
    Paired F (NormalField.move A B) := by
  intro p q
  rw [move_apply,move_apply,map_smulₛₗ,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,
    map_smul,map_sub,a,b,b,a,show starRingEnd ℂ Complex.I = -Complex.I from Complex.conj_I]
  simp only [smul_eq_mul]
  ring

theorem Paired.scale {F : Pairing} {A : Op Wave} (a : Paired F A) (r : ℂ) (hr : conj r = r) :
    Paired F (r • A) := by
  intro x y
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smulₛₗ,LinearMap.smul_apply,
    show starRingEnd ℂ r = r from hr,map_smul,a]

/-- For each window we need only one derivative killing all tests which
miss the window, and one position translated by a nonzero constant. -/
theorem local_no_form (F : Pairing) {N : R} (hn : N ≠ 0)
    (h : ∀ f : R, 0 < avg ((N*f)^2) →
      ∃ P A : Op Wave, Paired F P ∧ (∀ p, Clear f p → P p = 0) ∧
        ∃ c : ℂ, c ≠ 0 ∧ move P A = c • (1 : Op Wave)) : F = 0 := by
  apply simultaneous_at F hn
  intro f hf p q hp hq
  obtain ⟨P,A,hs,hz,c,hc,e⟩ := h f hf
  have t := congrArg (F p) (LinearMap.congr_fun e q)
  rw [move_apply,hz _ hq,map_zero,sub_zero,map_smul,← hs,hz _ hp,map_zero,
    LinearMap.zero_apply,smul_zero,LinearMap.smul_apply,Module.End.one_apply,map_smul] at t
  exact (smul_eq_zero.mp t.symm).resolve_left hc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def pull (j : Wave →ₗ[ℂ] E) : Pairing :=
  { toFun := fun p =>
      { toFun := fun q => ⟪j p,j q⟫_ℂ
        map_add' := fun x y => by rw [map_add,inner_add_right]
        map_smul' := fun c x => by rw [map_smul,inner_smul_right,RingHom.id_apply,smul_eq_mul] }
    map_add' := fun x y => by
      apply LinearMap.ext
      intro q
      exact (congrArg (fun r => ⟪r,j q⟫_ℂ) (j.map_add x y)).trans (inner_add_left _ _ _)
    map_smul' := fun c x => by
      apply LinearMap.ext
      intro q
      exact (congrArg (fun r => ⟪r,j q⟫_ℂ) (j.map_smul c x)).trans (inner_smul_left _ _ _) }

theorem pull_zero {j : Wave →ₗ[ℂ] E} (e : pull j = 0) : j = 0 := by
  apply LinearMap.ext
  intro x
  change j x = 0
  suffices ⟪j x,j x⟫_ℂ = 0 from inner_self_eq_zero.mp this
  change pull j x x = 0
  rw [e]
  rfl
#print axioms Paired.move
#print axioms Paired.scale
#print axioms local_no_form
#print axioms pull_zero
end ADM.Quantum.NormalField
