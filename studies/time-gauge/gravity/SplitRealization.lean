import SplitRecovery
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Concrete Hilbert realization of the occupation polynomials -/
noncomputable section
namespace ADM.SplitWick.Realization
open MvPolynomial Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 700000

/-- Finite occupation vectors on a possibly infinite set of modes. -/
abbrev Occ (β κ : Type) := (β × κ) →₀ ℕ

/-- Square-summable coordinates in the normalized occupation basis. -/
abbrev H (β κ : Type) : Type := ℓ²(Occ β κ,ℂ)

theorem complete (β κ : Type) : CompleteSpace (H β κ) := inferInstance

private def weighted (β κ : Type) (p : Grid.Poly β κ) : H β κ :=
  ⟨fun n => (Real.sqrt (Grid.weight n) : ℂ) * coeff n p,by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
    apply summable_of_ne_finset_zero (s:=p.support)
    intro n hn
    simp [notMem_support_iff.mp hn]⟩

/-- Multiply each polynomial coefficient by the square root of its
occupation factorial to pass to normalized coordinates. -/
def J (β κ : Type) : Grid.Poly β κ →ₗ[ℂ] H β κ where
  toFun := weighted β κ
  map_add' p q := by
    refine lp.ext (funext fun n => ?_)
    change (_:ℂ) * coeff n (p+q) = _ * coeff n p + _ * coeff n q
    rw [coeff_add,mul_add]
  map_smul' c p := by
    refine lp.ext (funext fun n => ?_)
    change (_:ℂ) * coeff n (c • p) = c * (_ * coeff n p)
    rw [coeff_smul,smul_eq_mul,mul_left_comm]

variable {β κ : Type}

@[simp] theorem J_apply (p : Grid.Poly β κ) (n : Occ β κ) :
    J β κ p n = (Real.sqrt (Grid.weight n) : ℂ) * coeff n p := rfl

theorem J_inner (p q : Grid.Poly β κ) :
    ⟪J β κ p,J β κ q⟫_ℂ = Grid.gram p q := by
  rw [lp.inner_eq_tsum,tsum_eq_sum (s:=p.support),Grid.gram,MvPolynomial.sum_def]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [J_apply,J_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    have hs : (Real.sqrt (Grid.weight n) : ℂ)^2 = (Grid.weight n : ℂ) := by
      rw [←Complex.ofReal_pow,Real.sq_sqrt (Grid.weight_pos n).le]
    calc
      _ = (Real.sqrt (Grid.weight n) : ℂ)^2 * (conj (coeff n p) * coeff n q) := by ring
      _ = _ := by rw [hs]
  intro n hn
  rw [J_apply,notMem_support_iff.mp hn,mul_zero,inner_zero_left]

theorem J_injective (β κ : Type) : Function.Injective (J β κ) := by
  intro p q hp
  apply MvPolynomial.ext
  intro n
  have he := congrArg (fun z : H β κ => z n) hp
  have h : (Real.sqrt (Grid.weight n) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (Grid.weight_pos n)
  exact mul_left_cancel₀ h he

/-- One normalized coordinate of amplitude z. -/
def occupant (n : Occ β κ) (z : ℂ) : Grid.Poly β κ :=
  monomial n ((Real.sqrt (Grid.weight n) : ℂ)⁻¹ * z)

open scoped Classical in
theorem J_occupant (n : Occ β κ) (z : ℂ) :
    J β κ (occupant n z) = lp.single 2 n z := by
  refine lp.ext (funext fun m => ?_)
  rw [J_apply,occupant,coeff_monomial]
  by_cases hm : n = m
  · subst m
    have h : (Real.sqrt (Grid.weight n) : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (Grid.weight_pos n)
    rw [if_pos rfl,mul_inv_cancel_left₀ h,lp.single_apply_self]
  rw [if_neg hm,mul_zero,lp.single_apply,Pi.single_eq_of_ne (Ne.symm hm)]

theorem J_dense (β κ : Type) : DenseRange (J β κ) := by
  classical
  intro z
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) z) ?_
  refine Eventually.of_forall fun s => ⟨∑ n ∈ s, occupant n (z n),?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ => J_occupant n (z n)

theorem realizes (β κ : Type) : Recovery.Realizes (J β κ) :=
  ⟨J_inner,J_dense β κ⟩

#print axioms Occ
#print axioms H
#print axioms complete
#print axioms J
#print axioms J_apply
#print axioms J_inner
#print axioms J_injective
#print axioms occupant
#print axioms J_occupant
#print axioms J_dense
#print axioms realizes
end ADM.SplitWick.Realization
