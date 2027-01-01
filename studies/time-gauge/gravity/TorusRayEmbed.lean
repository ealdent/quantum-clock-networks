import TorusAntiWickCompression
import TorusAntiWickCylinder
import TorusAntiWickSquare

/-! # Insert finitely many oscillators with the vacuum in every other mode -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
variable {S : Finset Site}

private theorem embedding (S : Finset Site) :
    Orthonormal ℂ (fun μ : Occ S => basis AllMode (μ.map (embed S))) :=
  (basis AllMode).orthonormal.comp _ (Multiset.map_injective (embed S).injective)

def insert (S : Finset Site) : Fock (Mode S) →ₗᵢ[ℂ] Space :=
  (embedding S).orthogonalFamily.linearIsometry

theorem insert_basis (μ : Occ S) :
    insert S (basis (Mode S) μ) = basis AllMode (μ.map (embed S)) := by
  have h : basis (Mode S) μ = lp.single 2 μ (1 : ℂ) := (basis _).repr_self μ
  rw [h,insert,OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply,one_smul]

theorem insert_entry (x : Fock (Mode S)) (μ : Occ S) :
    ⟪basis AllMode (μ.map (embed S)),insert S x⟫_ℂ = x μ := by
  rw [← insert_basis,LinearIsometry.inner_map_map,basis_left]

variable (f : (Mode S → ℂ) → ℝ) (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
include hf hC

theorem insert_inner (x y : Fock (Mode S)) :
    ⟪insert S x,operator (cylinder f) (cylinder_measurable hf) (cylinder_bound hC) (insert S y)⟫_ℂ =
    ⟪x,AntiWick.operator f hf hC y⟫_ℂ := by
  let J := (insert S).toContinuousLinearMap
  let A := operator (cylinder f) (cylinder_measurable hf) (cylinder_bound hC)
  let B := AntiWick.operator f hf hC
  let T := J.adjoint.comp (A.comp J)
  have e (μ : Occ S) : T (basis (Mode S) μ) = B (basis (Mode S) μ) := by
    apply lp.ext
    funext ν
    rw [← basis_left,← basis_left]
    change ⟪basis _ ν,J.adjoint (A (J (basis _ μ)))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪insert S (basis _ ν),A (insert S (basis _ μ))⟫_ℂ = _
    rw [insert_basis,insert_basis,operator_matrix,AntiWick.operator_matrix]
    exact matrix_embed f hf ν μ
  have h : T y = B y := by
    refine (T.hasSum ((basis _).hasSum_repr y)).unique ?_
    refine (B.hasSum ((basis _).hasSum_repr y)).congr_fun fun μ => ?_
    rw [map_smul,map_smul,e]
  change ⟪J x,A (J y)⟫_ℂ = ⟪x,B y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,← h]
  rfl

theorem insert_diagonal (w : Mode S → ℂ) :
    (⟪insert S (coherent w),operator (cylinder f) (cylinder_measurable hf) (cylinder_bound hC)
      (insert S (coherent w))⟫_ℂ).re =
      ∫ z, f z * Real.exp (-(∑ i, ‖w i-z i‖^2)) ∂area (Mode S) := by
  rw [insert_inner f hf hC,coherent_diagonal f hf hC,Complex.ofReal_re]

#print axioms insert_entry
#print axioms insert_inner
#print axioms insert_diagonal
end ADM.Quantum.AntiWick.Infinite.Ray
