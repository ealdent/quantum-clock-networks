import TorusReversalFock
import TorusReversalLaw

/-! # The anti-Wick operator under canonical reversal -/
noncomputable section
namespace ADM.Quantum.Reversal
open TorusSpace Wheeler Filter
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite
open LatticeCharge (Site)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
open Bargmann (mono)
variable {f g : (AllMode → ℂ) → ℝ}

theorem coeff_tau (μ : AllOcc) (z : AllMode → ℂ) :
    coeff (occ μ) (tau z) = conj (coeff μ z) := by
  change coeff (μ.map swap.toEmbedding) (tau z) = _
  rw [coeff_embed,coeff,coeff,map_div₀,Complex.conj_ofReal]
  congr 1
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons i μ ih =>
    rw [Bargmann.mono_cons,ih,Bargmann.mono_cons,map_mul]
    simp [Function.comp_apply]

theorem matrix_reverse (ht : ∀ z, g (tau z) = f z) (μ ν : AllOcc) :
    matrix g (occ μ) (occ ν) = conj (matrix f μ ν) := by
  have h := law_tau.integral_comp tauEquiv.measurableEmbedding
    (fun z => coeff (occ μ) z * (g z : ℂ) * conj (coeff (occ ν) z))
  rw [matrix,matrix,← h,← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [coeff_tau,coeff_tau,ht,map_mul,map_mul,Complex.conj_ofReal]

def reverseReal : Space →L[ℝ] Space :=
  ({ toFun := reverseOn
     map_add' := reverseOn_add
     map_smul' := by
       intro r x
       refine lp.ext (funext fun μ => ?_)
       change conj (r • x (occ μ)) = r • conj (x (occ μ))
       rw [Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal] } :
       Space →ₗ[ℝ] Space).mkContinuous 1 (by intro x; rw [one_mul]; exact (reverseOn_norm _).le)

variable (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
  (hg : Measurable g) {D : ℝ} (hD : ∀ z, |g z| ≤ D)

theorem operator_reverse_basis (ht : ∀ z, g (tau z) = f z) (ν : AllOcc) :
    operator g hg hD (reverseOn (basis AllMode ν)) =
      reverseOn (operator f hf hC (basis AllMode ν)) := by
  refine lp.ext (funext fun μ => ?_)
  rw [reverseOn_basis,reverseOn_apply,← basis_left (ι:=AllMode) μ,
    ← basis_left (ι:=AllMode) (occ μ),operator_matrix,operator_matrix]
  simpa only [occ_occ] using matrix_reverse ht (occ μ) ν

private theorem reverse_basis_ext (A B : Space →L[ℂ] Space)
    (ht : ∀ μ, B (reverseOn (basis AllMode μ)) = reverseOn (A (basis AllMode μ)))
    (x : Space) : B (reverseOn x) = reverseOn (A x) := by
  have h := (basis AllMode).hasSum_repr x
  have hu := B.hasSum (reverseReal.hasSum h)
  have hv := reverseReal.hasSum (A.hasSum h)
  have he (μ : AllOcc) (z : ℂ) :
      reverseReal (A (z • basis AllMode μ)) = B (reverseReal (z • basis AllMode μ)) := by
    change reverseOn (A (z • basis AllMode μ)) = B (reverseOn (z • basis AllMode μ))
    rw [map_smul,reverseOn_smul,reverseOn_smul,map_smul,ht]
  exact hu.unique (hv.congr_fun fun μ => (he μ ((basis AllMode).repr x μ)).symm)

theorem operator_reverse (ht : ∀ z, g (tau z) = f z) (x : Space) :
    operator g hg hD (reverseOn x) = reverseOn (operator f hf hC x) :=
  reverse_basis_ext (operator f hf hC) (operator g hg hD)
    (operator_reverse_basis hf hC hg hD ht) x

theorem physical_reverse
    (hi : ∀ j : I, AntiWick.Invariant (AntiWick.Infinite.component j) f)
    (hj : ∀ j : I, AntiWick.Invariant (AntiWick.Infinite.component j) g)
    (ht : ∀ z, g (tau z) = f z) (x : ↥neutral) :
    physical g hg hD hj (J x) = J (physical f hf hC hi x) :=
  Subtype.ext (operator_reverse hf hC hg hD ht x.val)

#print axioms coeff_tau
#print axioms matrix_reverse
#print axioms operator_reverse
#print axioms physical_reverse
end ADM.Quantum.Reversal
