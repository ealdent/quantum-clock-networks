import SplitUnitBase
import SplitRecoveryPulse

/-! # Occupation expansion in any Gram realization -/
noncomputable section
namespace ADM.SplitWick.FiniteCut
open Grid MvPolynomial
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2200
variable {β κ : Type}
open Recovery
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {I : Finset ((β × κ) →₀ ℕ)} {A : Op β κ}


open scoped Classical

theorem proj_basis (I : Finset ((β × κ) →₀ ℕ)) (n : (β × κ) →₀ ℕ) :
    proj I (basis n) = if n ∈ I then basis n else 0 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_proj]
  by_cases h : n = m
  · subst m
    by_cases hn : n ∈ I <;> simp [hn]
  by_cases hn : n ∈ I <;> simp [hn,basis,number,h]

theorem proj_expansion (I : Finset ((β × κ) →₀ ℕ)) (u : Poly β κ) :
    proj I u = ∑ n ∈ I, gram (basis n) u • basis n := by
  induction u using MvPolynomial.induction_on' with
  | add u v hu hv =>
    simp only [map_add,hu,hv,gram_add_right,add_smul,Finset.sum_add_distrib]
  | monomial n c =>
    rw [Wave.monomial_basis,map_smul,proj_basis]
    simp only [gram_smul_right,basis_gram,mul_smul,←Finset.smul_sum]
    simp [ite_smul]

/-- The preservation of the Gram product and density already force linearity. -/
def embedding (hJ : Realizes J) : Poly β κ →ₗ[ℂ] H where
  toFun := J
  map_add' u v := by
    refine ext_inner_left ℂ fun x => hJ.dense.induction_on
      (p:=fun w => ⟪w,J (u+v)⟫_ℂ = ⟪w,J u + J v⟫_ℂ) x
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
    intro p
    rw [inner_add_right,hJ.inner,hJ.inner,hJ.inner,gram_add_right]
  map_smul' c u := by
    refine ext_inner_right ℂ fun x => ?_
    rw [RingHom.id_apply,hJ.scale_test,inner_smul_left]

theorem embed_sum {ι : Type} (hJ : Realizes J) (s : Finset ι)
    (z : ι → ℂ) (u : ι → Poly β κ) :
    J (∑ i ∈ s, z i • u i) = ∑ i ∈ s, z i • J (u i) := by
  change embedding hJ (∑ i ∈ s, z i • u i) = ∑ i ∈ s, z i • embedding hJ (u i)
  simp only [map_sum,map_smul]

theorem compress_expansion (hJ : Realizes J) (I : Finset ((β × κ) →₀ ℕ))
    (A : Op β κ) (u : Poly β κ) :
    J (compress I A u) = ∑ n ∈ I, ⟪J (basis n),J u⟫_ℂ • J (compress I A (basis n)) := by
  have he : compress I A (proj I u) = compress I A u := by
    rw [compress_apply,proj_on (proj_support I u),compress_apply]
  rw [←he,proj_expansion]
  simp only [map_sum,map_smul,embed_sum hJ,hJ.inner]

#print axioms proj_basis
#print axioms proj_expansion
#print axioms embedding
#print axioms embed_sum
#print axioms compress_expansion
end ADM.SplitWick.FiniteCut
