import TorusQuadraticLettersCut
/-! # Active matrix units on full Fock space -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral)
open LatticeCharge (Site)
open AntiWick.Infinite (momentum ket)
open Fluct (E seat seats_cover count_seat E_basis E_adjoint E_coord)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open scoped Classical
variable {A : Finset Site} {μ ν κ : AllOcc}

namespace Letters
abbrev RestSpace (A : Finset Site) := ↥(ℓ²(Rest A, ℂ))

def restBasis (A : Finset Site) : HilbertBasis (Rest A) ℂ (RestSpace A) :=
  ⟨LinearIsometryEquiv.refl ℂ _⟩

theorem orthonormal (A : Finset Site) (μ : AllOcc) :
    Orthonormal ℂ (fun r : Rest A => basis AllMode (μ + r.val)) :=
  (basis AllMode).orthonormal.comp (fun r : Rest A => μ + r.val)
    fun _ _ h => Subtype.ext (add_left_cancel h)

/-- Insert a fixed active occupation over all spectator states. -/
def insert (A : Finset Site) (μ : AllOcc) : RestSpace A →ₗᵢ[ℂ] Space :=
  (orthonormal A μ).orthogonalFamily.linearIsometry

theorem insert_basis (A : Finset Site) (μ : AllOcc) (r : Rest A) :
    insert A μ (restBasis A r) = basis AllMode (μ + r.val) := by
  have he : restBasis A r = lp.single 2 r (1 : ℂ) := (restBasis A).repr_self r
  rw [he,insert,OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply,one_smul]

theorem insert_adjoint_basis (hb : Inside A ν) (κ : AllOcc) :
    (insert A ν).toContinuousLinearMap.adjoint (basis AllMode κ) =
      if insideOcc A κ = ν then restBasis A (rest A κ) else 0 := by
  apply (restBasis A).repr.injective
  apply lp.ext
  funext r
  rw [HilbertBasis.repr_apply_apply,ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap,insert_basis,
    orthonormal_iff_ite.mp (basis AllMode).orthonormal,
    HilbertBasis.repr_apply_apply]
  simp only [add_eq hb]
  by_cases h : insideOcc A κ = ν
  · rw [if_pos h,orthonormal_iff_ite.mp (restBasis A).orthonormal]
    simp [h]
  simp [h]

/-- The partial isometry changing ν to μ and retaining the spectators. -/
def full (A : Finset Site) (μ ν : AllOcc) : Space →L[ℂ] Space :=
  (insert A μ).toContinuousLinearMap.comp (insert A ν).toContinuousLinearMap.adjoint

theorem full_basis (μ : AllOcc) (hb : Inside A ν) (κ : AllOcc) :
    full A μ ν (basis AllMode κ) =
      if insideOcc A κ = ν then basis AllMode (μ + outsideOcc A κ) else 0 := by
  rw [full,ContinuousLinearMap.comp_apply,insert_adjoint_basis hb]
  split
  · exact insert_basis A μ _
  exact map_zero _

theorem full_norm (A : Finset Site) (μ ν : AllOcc) : ‖full A μ ν‖ ≤ 1 := by
  have hn : ‖(insert A ν).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [full,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.norm_map]
  exact ContinuousLinearMap.le_of_opNorm_le _ hn x

theorem full_adjoint (A : Finset Site) (μ ν : AllOcc) :
    (full A μ ν).adjoint = full A ν μ := by
  rw [full,full,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]

theorem full_coord (ha : Inside A μ) (ν κ : AllOcc) (x : Space) :
    full A μ ν x κ = if insideOcc A κ = μ then x (ν + outsideOcc A κ) else 0 := by
  rw [← basis_left,← ContinuousLinearMap.adjoint_inner_left,full_adjoint,full_basis _ ha]
  split
  · exact basis_left _ _
  exact inner_zero_left _

theorem full_mul (μ : AllOcc) (hb : Inside A ν) (hc : Inside A κ)
    {τ : AllOcc} (hd : Inside A τ) :
    full A μ ν * full A κ τ = if ν = κ then full A μ τ else 0 := by
  refine Fluct.on_seats (.inl 0) ?_
  intro k r
  let σ := seat (.inl 0) k r
  have hi : insideOcc A (κ + outsideOcc A σ) = κ := inside_add hc (rest A σ)
  have ho : outsideOcc A (κ + outsideOcc A σ) = outsideOcc A σ := outside_add hc (rest A σ)
  by_cases he : ν = κ
  · subst ν
    rw [if_pos rfl,ContinuousLinearMap.mul_apply,full_basis _ hd,full_basis _ hd]
    split
    · rw [full_basis _ hc,hi,ho,if_pos rfl]
    exact map_zero _
  rw [if_neg he,ContinuousLinearMap.mul_apply,full_basis _ hd]
  split
  · rw [full_basis _ hb,hi,if_neg (Ne.symm he)]
    rfl
  exact map_zero _

#print axioms full_basis
#print axioms full_norm
#print axioms full_coord
#print axioms full_mul
end Letters

end ADM.Quantum.Osgood.Quadratic
