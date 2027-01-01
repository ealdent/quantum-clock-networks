import SplitWickMatrix
import Mathlib.Order.Preorder.Finite

/-! # A finite test for equality of polynomial Wick operators

The minimum of the support in the coordinate order survives multiplication
by the truncated vacuum kernel. It therefore supplies a witness matrix
element. No convergence or nondegeneracy assumption on a functional is used.
-/
noncomputable section
namespace ADM.SplitWick.Grid
open MvPolynomial Finsupp
open scoped ComplexConjugate
set_option maxHeartbeats 600000
variable {σ α κ : Type}

/-- A minimal monomial of P cannot receive shifted terms from the kernel. -/
theorem kernel_minimal (P : BiPoly σ) {e : σ ⊕ σ →₀ ℕ}
    (he : Minimal (· ∈ P.support) e) (S : Finset (σ →₀ ℕ)) (hz : 0 ∈ S) :
    coeff e (P * kernel S) = coeff e P := by
  classical
  rw [kernel,Finset.mul_sum,coeff_sum,Finset.sum_eq_single_of_mem 0 hz]
  · have hzero : (0 : σ →₀ ℕ).sumElim (0 : σ →₀ ℕ) = 0 := by
      ext i
      cases i <;> simp
    simp [hzero]
  intro k _ hk
  rw [coeff_mul_monomial']
  split
  · rename_i hle
    suffices h : e - k.sumElim k ∉ P.support by rw [MvPolynomial.notMem_support_iff.mp h,zero_mul]
    intro h
    have ht : e - k.sumElim k = e := le_antisymm tsub_le_self (he.2 h tsub_le_self)
    have hc := tsub_add_cancel_of_le hle
    rw [ht] at hc
    have hzero : k.sumElim k = 0 := add_left_cancel (hc.trans (add_zero e).symm)
    exact hk (Finsupp.ext fun i => DFunLike.congr_fun hzero (Sum.inl i))
  rfl

/-- There is a witness with exponents already in the support of P. -/
theorem kernel_witness (P : BiPoly σ) (hp : P ≠ 0) :
    ∃ n m : σ →₀ ℕ, n.sumElim m ∈ P.support ∧
      coeff (n.sumElim m) (P * kernel (below_finite n).toFinset) ≠ 0 := by
  obtain ⟨e,he⟩ := Finset.exists_minimal (MvPolynomial.support_nonempty.mpr hp)
  obtain ⟨⟨n,m⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective e
  refine ⟨n,m,he.1,?_⟩
  have hz : 0 ∈ (below_finite n).toFinset := (below_finite n).mem_toFinset.mpr (show 0 ≤ n from fun i => Nat.zero_le (n i))
  rw [kernel_minimal P (e:=n.sumElim m) he _ hz]
  exact MvPolynomial.mem_support_iff.mp he.1

/-- The normalized polynomials separate endomorphisms in both arguments. -/
theorem basis_separates (T : Module.End ℂ (MvPolynomial σ ℂ))
    (h : ∀ n m : σ →₀ ℕ, gram (basis n) (T (basis m)) = 0) : T = 0 := by
  have hz (n : σ →₀ ℕ) : (Real.sqrt (weight n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos n)).ne'
  have hnum (m : σ →₀ ℕ) : T (number m) = 0 := by
    apply MvPolynomial.ext
    intro n
    have hn := h n m
    rw [basis,basis,gram_smul_left,map_inv₀,Complex.conj_ofReal,map_smul,
      gram_smul_right,number,gram_monomial] at hn
    have hw : (weight n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos n).ne'
    simpa [hz,hw] using hn
  apply LinearMap.ext
  intro f
  change T f = 0
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add,hf,hg,zero_add]
  | monomial m c =>
    have hm : monomial m c = c • (number m) := by
      rw [number,smul_monomial,smul_eq_mul,mul_one]
    rw [hm,map_smul,hnum,smul_zero]

#print axioms kernel_minimal
#print axioms kernel_witness
#print axioms basis_separates
end ADM.SplitWick.Grid
