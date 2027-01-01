import TorusAntiWickGlobalSelection
import TorusAntiWickGlobalOrder
import TorusAntiWickLattice

/-! # The closed zero-momentum space and its physical anti-Wick operators -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open ProbabilityTheory

open TorusSpace Wheeler
open LatticeCharge (Site)

abbrev AllOcc := Multiset AllMode
abbrev Space := Fock AllMode

def neutral : Submodule ℂ Space where
  carrier := {x | ∀ μ, momentum μ ≠ 0 → x μ = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy μ h := by change x μ + y μ = 0; rw [hx μ h,hy μ h,add_zero]
  smul_mem' c x hx μ h := by change c • x μ = 0; rw [hx μ h,smul_zero]

theorem mem_neutral (x : Space) : x ∈ neutral ↔ ∀ μ, momentum μ ≠ 0 → x μ = 0 := Iff.rfl

theorem neutral_closed : IsClosed (neutral : Set Space) := by
  change IsClosed {x : Space | ∀ μ, momentum μ ≠ 0 → x μ = 0}
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun μ => isClosed_iInter fun _ => ?_
  simp_rw [← basis_left]
  exact isClosed_eq (innerSL ℂ (basis AllMode μ)).continuous continuous_const

instance neutral_complete : CompleteSpace neutral := neutral_closed.completeSpace_coe

theorem basis_mem (μ : AllOcc) (hμ : momentum μ = 0) : basis AllMode μ ∈ neutral := by
  intro ν hn
  have hne : ν ≠ μ := fun h => hn (h ▸ hμ)
  rw [← basis_left,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg hne]

def ket (μ : AllOcc) (hμ : momentum μ = 0) : neutral := ⟨basis AllMode μ,basis_mem μ hμ⟩

theorem ket_unit (μ : AllOcc) (hμ : momentum μ = 0) : ‖ket μ hμ‖ = 1 :=
  (basis AllMode).orthonormal.1 μ

def vacuum : neutral := ket 0 rfl

theorem vacuum_unit : ‖vacuum‖ = 1 := ket_unit _ _

variable (f : (AllMode → ℂ) → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (hi : ∀ j : I, Invariant (component j) f)
include hi

theorem matrix_sector {μ ν : AllOcc} (h : matrix f μ ν ≠ 0) : momentum μ = momentum ν :=
  funext fun j => selection (hi j) h

include hf hC

theorem operator_preserves {x : Space} (hx : x ∈ neutral) : operator f hf hC x ∈ neutral := by
  intro μ hm
  have h := (innerSL ℂ (basis AllMode μ)).hasSum
    ((operator f hf hC).hasSum ((basis AllMode).hasSum_repr x))
  rw [← basis_left]
  refine h.unique ?_
  refine (hasSum_zero (α:=ℂ) (β:=AllOcc)).congr_fun fun ν => ?_
  change ⟪basis AllMode μ,operator f hf hC (x ν • basis AllMode ν)⟫_ℂ = 0
  rw [map_smul,inner_smul_right,operator_matrix]
  by_cases hn : momentum ν = 0
  · have ht : matrix f μ ν = 0 := by
      by_contra hne
      exact hm ((matrix_sector f hi hne).trans hn)
    rw [ht,mul_zero]
  · rw [(mem_neutral x).mp hx ν hn,zero_mul]

def physical : ↥neutral →L[ℂ] ↥neutral :=
  ((operator f hf hC).comp neutral.subtypeL).codRestrict neutral
    (fun x => operator_preserves f hf hC hi x.property)

@[simp] theorem physical_apply (x : neutral) :
    (physical f hf hC hi x).val = operator f hf hC x.val := rfl

theorem physical_matrix (μ ν : AllOcc) (hμ : momentum μ = 0) (hν : momentum ν = 0) :
    ⟪ket μ hμ,physical f hf hC hi (ket ν hν)⟫_ℂ = matrix f μ ν :=
  operator_matrix f hf hC μ ν

theorem physical_norm : ‖physical f hf hC hi‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (bound_nonneg f hC) fun x => ?_
  exact (operator f hf hC).le_of_opNorm_le (operator_norm f hf hC) x.val

theorem physical_selfAdjoint : IsSelfAdjoint (physical f hf hC hi) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (operator_selfAdjoint f hf hC)) x.val y.val

theorem physical_order {a b : ℝ} (ha : ∀ z, a ≤ f z) (hb : ∀ z, f z ≤ b) (x : neutral) :
    a * ‖x‖^2 ≤ (⟪x,physical f hf hC hi x⟫_ℂ).re ∧
      (⟪x,physical f hf hC hi x⟫_ℂ).re ≤ b * ‖x‖^2 :=
  order_bounds f hf hC ha hb x.val

variable (g : (AllMode → ℂ) → ℝ) (hg : Measurable g) {D : ℝ} (hD : ∀ z, |g z| ≤ D)
    (hj : ∀ j : I, Invariant (component j) g)
include hg hD hj

theorem physical_distance {K : ℝ} (h : ∀ z, |f z - g z| ≤ K) :
    ‖physical f hf hC hi - physical g hg hD hj‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans (h 0)) fun x => ?_
  exact (operator f hf hC - operator g hg hD).le_of_opNorm_le
    (operator_distance f hf hC g hg hD h) x.val

#print axioms vacuum_unit
#print axioms operator_preserves
#print axioms physical_selfAdjoint
#print axioms physical_distance
#print axioms physical_matrix

end ADM.Quantum.AntiWick.Infinite
