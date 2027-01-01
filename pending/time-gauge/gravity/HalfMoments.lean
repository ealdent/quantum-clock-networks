import HalfMomentsFactor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The exact algebraic spatial coinvariants of the half-density polynomial space

Every polynomial with identically zero variance polynomial is an actual
finite sum of spatial derivatives. The quotient is a vector space and
not a quotient algebra. No closure or boundedness assumption is present.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments
open TorusSpace Polynomial Variance
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 225000
set_option maxHeartbeats 1100000

/-- The algebraic span. Every member is a finite linear combination. -/
def spatial : Submodule ℂ P := Submodule.span ℂ {p | ∃ Y q, p = D Y q}

theorem derivative_mem (Y : Vec R) (p : P) : D Y p ∈ spatial :=
  Submodule.subset_span ⟨Y,p,rfl⟩

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem vanishes_on (L : P →ₗ[ℂ] W) :
    spatial ≤ LinearMap.ker L ↔ ∀ Y p, L (D Y p) = 0 := by
  refine ⟨fun h Y p => h (derivative_mem Y p),fun h => ?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨Y,p,rfl⟩
  exact h Y p

theorem spatial_eq : spatial = LinearMap.ker poly := by
  refine le_antisymm ((vanishes_on poly).mpr poly_D) ?_
  intro p hp
  by_contra hn
  obtain ⟨ℓ,he,hs⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hi : Invariant ℓ := by
    intro Y q
    have hq : ℓ (D Y q) ∈ spatial.map ℓ := ⟨_,derivative_mem Y q,rfl⟩
    rwa [hs,Submodule.mem_bot] at hq
  obtain ⟨r,hr,_⟩ := factor ℓ hi
  exact he (by rw [← hr,LinearMap.comp_apply,show poly p = 0 from hp,map_zero])

theorem mem_spatial (p : P) : p ∈ spatial ↔ poly p = 0 := by
  rw [spatial_eq,LinearMap.mem_ker]

theorem spatial_iff_moments (p : P) : p ∈ spatial ↔ ∀ a : ℝ, Variance.moment a p = 0 :=
  (mem_spatial p).trans (poly_zero_iff p)

theorem reduce (p : P) : p - unitLift (poly p) ∈ spatial := by
  rw [mem_spatial,map_sub,poly_unitLift,sub_self]

/-- Linear isomorphism induced by the actual variance polynomial. -/
def coinvariants : (P ⧸ spatial) ≃ₗ[ℂ] ℂ[X] :=
  (Submodule.quotEquivOfEq _ _ spatial_eq).trans
    (poly.quotKerEquivOfSurjective poly_surjective)

theorem coinvariants_mk (p : P) : coinvariants (spatial.mkQ p) = poly p := rfl

/-- A universal property, also for vector-valued amplitudes. -/
theorem factor_map (L : P →ₗ[ℂ] W) (h : ∀ Y p, L (D Y p) = 0) :
    ∃! r : ℂ[X] →ₗ[ℂ] W, r.comp poly = L := by
  refine ⟨L.comp unitLift,?_,?_⟩
  · apply LinearMap.ext
    intro p
    have e : L (p - unitLift (poly p)) = 0 := (vanishes_on L).mpr h (reduce p)
    rw [map_sub,sub_eq_zero] at e
    exact e.symm
  · intro r hr
    rw [← hr,LinearMap.comp_assoc,poly_section,LinearMap.comp_id]

/-- The quotient cannot inherit multiplication of representatives. -/
theorem not_ideal : field 1 ∈ spatial ∧ field 1 * field 1 ∉ spatial := by
  rw [mem_spatial,mem_spatial,poly_field,← sq,poly_sq_unit]
  exact ⟨rfl,X_ne_zero⟩

/-- The variance map itself fails multiplicativity. -/
theorem not_multiplicative :
    ¬ ∀ p q : P, poly (p*q) = poly p * poly q := by
  intro h
  have e := h (field 1) (field 1)
  rw [← sq,poly_sq_unit,poly_field,mul_zero] at e
  exact X_ne_zero e

#print axioms spatial_eq
#print axioms spatial_iff_moments
#print axioms coinvariants
#print axioms coinvariants_mk
#print axioms factor_map
#print axioms not_ideal
end ADM.Quantum.HalfFock.Moments
