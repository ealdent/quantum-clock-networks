import SplitADMKinetic
import SplitADMGeometry
import SplitWickLimit

/-! # Site relabeling and the action of Wick blocks on the vacuum -/
noncomputable section
namespace ADM.Split.Peak
open SplitLimit SplitWick SplitADM
open Grid (Poly gram)
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

abbrev F (n : ℕ) := Grid.family (Site n) Slot 1

open MvPolynomial in
/-- The factorial inner product is unchanged by adjoining new, empty modes. -/
theorem gram_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (u v : MvPolynomial σ ℂ) :
    gram (rename f u) (rename f v) = gram u v := by
  induction u using MvPolynomial.induction_on generalizing v with
  | C c =>
    have e : (C c : MvPolynomial σ ℂ) = c • 1 := by rw [smul_eq_C_mul,mul_one]
    rw [e,map_smul,map_one,Grid.gram_smul_left,Grid.gram_smul_left,Grid.gram_unit,Grid.gram_unit]
    have h := coeff_rename_mapDomain f hf v 0
    rw [Finsupp.mapDomain_zero] at h
    rw [h]
  | add p q hp hq =>
    rw [map_add,Grid.gram_add_left,Grid.gram_add_left,hp,hq]
  | mul_X p i ih =>
    rw [map_mul,rename_X,mul_comm _ (X (f i)),mul_comm p,Grid.gram_raise,Grid.gram_raise,
      pderiv_rename hf,ih]

variable {n : ℕ}

/-- Multiplication of the underlying commuting symbols becomes ordinary
multiplication of creation polynomials when a Wick block acts on the vacuum. -/
theorem prod_vacuum (P Q : Chart n Slot) :
    (P.prod Q).wick (F n) 1 = P.wick (F n) 1 * Q.wick (F n) 1 := by
  simp only [Block.wick,Block.prod,F,LinearMap.sum_apply,LinearMap.smul_apply,
    Grid.vacuum,List.map_append,List.prod_append,Finset.sum_product,Finset.sum_mul,Finset.mul_sum,
    Complex.ofReal_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]

theorem symmetric (P : Chart n Slot) (u v : Poly (Site n) Slot) :
    gram (P.wick (F n) u) v = gram u (P.wick (F n) v) := by
  rw [←Grid.gram_symm,Block.wick,Wave.gram_sum,Wave.gram_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,Complex.conj_ofReal,Grid.gram_symm,Grid.wick_symmetric]

#print axioms gram_rename
#print axioms prod_vacuum
#print axioms symmetric
end ADM.Split.Peak
