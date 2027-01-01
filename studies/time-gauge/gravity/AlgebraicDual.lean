import AlgebraicCover
import ADMLinearLapse

/-! # The sum of the normal commutator ranges is the entire polynomial domain

This is an algebraic statement. It uses neither positivity nor a topology.
In particular the dual is the full algebraic dual. Only the realized
structure function, with its coefficient acting to the left of the
derivative, enters the proof. -/
noncomputable section
namespace ADM.Quantum.Algebraic
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 200000

theorem shifts_exhaust (W : Submodule ℂ Wave)
    (h : ∀ N M q, S N M q ∈ W) : W = ⊤ := by
  apply eq_top_iff.mpr
  intro p _
  exact exhaust W (fun b hb q hq => free_mem b q hq.free hb W (h b _) (h b _)) p

variable (A : R → Module.End ℂ Wave)

/-- No assumption on the individual actions beyond this commutator. -/
def Brackets : Prop := ∀ N M, br (A N) (A M) = Complex.I • S N M

theorem brackets_ADM (u : Interaction) (Λ : ℝ) : Brackets (H u Λ) := HH u Λ

variable {A}

theorem Brackets.exhausts (ha : Brackets A) (W : Submodule ℂ Wave)
    (h : ∀ N M q, br (A N) (A M) q ∈ W) : W = ⊤ := by
  apply shifts_exhaust
  intro N M q
  have e := W.smul_mem Complex.I⁻¹ (h N M q)
  rwa [ha N M,LinearMap.smul_apply,smul_smul,inv_mul_cancel₀ Complex.I_ne_zero,one_smul] at e

theorem Brackets.ranges (ha : Brackets A) :
    (⨆ N, ⨆ M, LinearMap.range (br (A N) (A M))) = ⊤ := by
  apply ha.exhausts
  intro N M q
  exact Submodule.mem_iSup_of_mem N (Submodule.mem_iSup_of_mem M ⟨q,rfl⟩)

theorem Brackets.normal_ranges (ha : Brackets A) :
    (⨆ N, LinearMap.range (A N)) = ⊤ := by
  apply ha.exhausts
  intro N M q
  rw [br_apply]
  exact Submodule.sub_mem _ (Submodule.mem_iSup_of_mem N ⟨_,rfl⟩)
    (Submodule.mem_iSup_of_mem M ⟨_,rfl⟩)

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (l : Wave →ₗ[ℂ] Y)

theorem Brackets.no_trace (ha : Brackets A)
    (h : ∀ N M p, l (A N (A M p)) = l (A M (A N p))) : l = 0 := by
  apply LinearMap.ker_eq_top.mp
  apply ha.exhausts
  intro N M p
  rw [LinearMap.mem_ker,br_apply,map_sub,h,sub_self]

theorem Brackets.no_eigen (ha : Brackets A) (c : R → ℂ)
    (h : ∀ N p, l (A N p) = c N • l p) : l = 0 := by
  apply ha.no_trace l
  intro N M p
  rw [h,h,h,h,smul_comm]

theorem Brackets.no_dual (ha : Brackets A)
    (h : ∀ N p, l (A N p) = 0) : l = 0 :=
  ha.no_trace l (fun N M _ => (h N _).trans (h M _).symm)

theorem no_dual (u : Interaction) (Λ : ℝ)
    (h : ∀ N p, l (H u Λ N p) = 0) : l = 0 :=
  (brackets_ADM u Λ).no_dual l h

theorem no_rigging (u : Interaction) (Λ : ℝ)
    (η : Wave → (Wave →ₗ[ℂ] ℂ)) (h : ∀ q N p, η q (H u Λ N p) = 0) : η = 0 :=
  funext (fun q => no_dual (η q) u Λ (h q))

#print axioms shifts_exhaust
#print axioms brackets_ADM
#print axioms Brackets.exhausts
#print axioms Brackets.ranges
#print axioms Brackets.normal_ranges
#print axioms Brackets.no_trace
#print axioms Brackets.no_eigen
#print axioms Brackets.no_dual
#print axioms no_dual
#print axioms no_rigging
end ADM.Quantum.Algebraic
