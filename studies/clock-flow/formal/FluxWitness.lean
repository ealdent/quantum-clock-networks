import ClockFlow.FluxSwap

/-! Every positive partial transpose passes the swap tests.
Every finite mixture of pure products passes them directly as well. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped ComplexConjugate ComplexOrder
variable {I : Type*}

def transposeB (W : Double I) : Double I :=
  Matrix.of fun x y => W (x.1,y.2) (y.1,x.2)

theorem phase_norm {u : I → ℂ} (h : Phases u) (i : I) : ‖u i‖ = 1 := by
  have t := congrArg norm (h i)
  rw [norm_mul,RCLike.norm_conj,norm_one] at t
  nlinarith [norm_nonneg (u i)]

variable [Fintype I] {W : Double I}

theorem phase_cap (h : W.PosSemidef) (x y : I × I) (z : ℂ) (n : ‖z‖ = 1) :
    2*(W x y * z).re ≤ (W x x).re + (W y y).re := by
  obtain ⟨G,g⟩ := gram_factor h
  rw [g,g,g,sum_mul,Complex.re_sum,Complex.re_sum,Complex.re_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  have q := Complex.re_le_norm (G k x * conj (G k y) * z)
  rw [norm_mul,norm_mul,n,mul_one,RCLike.norm_conj] at q
  rw [Complex.mul_conj,Complex.mul_conj,Complex.ofReal_re,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg (‖G k x‖-‖G k y‖)]

theorem test_upper (h : W.PosSemidef) (one : W.trace = 1)
    {u : I → ℂ} (k : Phases u) : testValue W u ≤ 1 := by
  have a : ∑ x, (W x x).re = 1 := by
    rw [← Complex.re_sum]
    exact congrArg Complex.re one
  have b : ∑ x : I × I, (W x.swap x.swap).re = 1 := by
    rw [← a]
    exact Fintype.sum_equiv (Equiv.prodComm I I) _ _ (fun _ => rfl)
  have v : 2*testValue W u ≤ 2 := by
    rw [testValue,mul_sum]
    calc
      _ ≤ ∑ x : I × I, ((W x x).re+(W x.swap x.swap).re) := by
        apply sum_le_sum
        intro x _
        exact phase_cap h _ _ _ (by rw [norm_mul,RCLike.norm_conj,phase_norm k,phase_norm k,one_mul])
      _ = 2 := by rw [sum_add_distrib,a,b]; norm_num
  linarith

theorem test_lower (h : (transposeB W).PosSemidef) (u : I → ℂ) : 0 ≤ testValue W u := by
  have t := (h.submatrix (fun i => (i,i))).2 u
  have f := (Complex.nonneg_iff.mp t).1
  simp only [dotProduct,mulVec,Pi.star_apply,submatrix_apply,transposeB,of_apply,mul_sum,
    Complex.re_sum] at f
  rw [testValue,Fintype.sum_prod_type]
  apply f.trans
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Prod.swap_prod_mk,starRingEnd_apply]
  congr 1
  ring

/-- The coefficients of a finite pure-product mixture can be
absorbed into the norms of the local vectors. -/
def Separable (W : Double I) : Prop :=
  ∃ (n : ℕ) (x y : Fin n → I → ℂ), ∀ i j a b, W (i,j) (a,b) =
    ∑ k, x k i * y k j * conj (x k a * y k b)

theorem Separable.ppt (h : Separable W) : (transposeB W).PosSemidef := by
  obtain ⟨n,x,y,f⟩ := h
  let M : Matrix (I × I) (Fin n) ℂ := Matrix.of fun i k => x k i.1 * conj (y k i.2)
  suffices transposeB W = M*Mᴴ by rw [this]; exact posSemidef_self_mul_conjTranspose _
  ext i j : 1
  simp only [transposeB,M,of_apply,f,Matrix.mul_apply,conjTranspose_apply,map_mul,
    ← starRingEnd_apply]
  apply sum_congr rfl
  intro k _
  simp
  ring

end ClockFlow.Flux.Record
