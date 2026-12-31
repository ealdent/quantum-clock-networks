import SignalInfo.Extension.OperatorPolar

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {ι κ : Type}

def HS (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :=
  Summable (fun i => ‖A (b i)‖^2)

def diagTrace (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) :=
  ∑' i, (⟪b i, A (b i)⟫_ℂ).re

omit [CompleteSpace H] in
theorem parsevalSq (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖^2) (‖x‖^2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
  have f (i : ι) : (⟪x,b i⟫_ℂ * ⟪b i,x⟫_ℂ).re = ‖⟪b i,x⟫_ℂ‖^2 := by
    rw [mul_comm,← inner_conj_symm (𝕜 := ℂ) x (b i),Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  simp only [f] at h
  rw [show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) x] at h
  exact h

omit [CompleteSpace H] in
theorem HS.entriesSum {b : HilbertBasis ι ℂ H} {A : H →L[ℂ] H} (a : HS b A)
    (e : HilbertBasis κ ℂ H) :
    Summable (fun z : ι × κ => ‖⟪e z.2, A (b z.1)⟫_ℂ‖^2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  exact ⟨fun i => (parsevalSq e (A (b i))).summable, Summable.congr a fun i => (parsevalSq e (A (b i))).tsum_eq.symm⟩

omit [CompleteSpace H] in
theorem HS.left {b : HilbertBasis ι ℂ H} {A : H →L[ℂ] H} (a : HS b A)
    (C : H →L[ℂ] H) : HS b (C * A) := by
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (Summable.mul_left (‖C‖^2) a)
  intro i
  rw [ContinuousLinearMap.mul_apply,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm _) 2

theorem traceSwap {b : HilbertBasis ι ℂ H} {A B : H →L[ℂ] H}
    (a : HS b A) (d : HS b B) :
    HasSum (fun i => (⟪b i, A (B (b i))⟫_ℂ).re) (diagTrace b (B * A)) := by
  let f (i j : ι) := (⟪b i,A (b j)⟫_ℂ * ⟪b j,B (b i)⟫_ℂ).re
  have s : Summable (Function.uncurry f) := by
    apply Summable.of_norm_bounded (((a.entriesSum b).prod_symm).add (d.entriesSum b))
    rintro ⟨i,j⟩
    change ‖(_ * _ : ℂ).re‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    dsimp only [Prod.swap_prod_mk]
    nlinarith [sq_nonneg (‖⟪b i,A (b j)⟫_ℂ‖ - ‖⟪b j,B (b i)⟫_ℂ‖)]
  have r (i) : HasSum (f i) (⟪b i,A (B (b i))⟫_ℂ).re := by
    simpa only [adjoint_inner_left] using
      Complex.hasSum_re (b.hasSum_inner_mul_inner (adjoint A (b i)) (B (b i)))
  have l (j) : HasSum (fun i => f i j) (⟪b j,B (A (b j))⟫_ℂ).re := by
    simpa only [f,adjoint_inner_left,mul_comm] using
      Complex.hasSum_re (b.hasSum_inner_mul_inner (adjoint B (b j)) (A (b j)))
  have m := s.prod.hasSum
  rw [diagTrace,show (fun i => (⟪b i,(B * A) (b i)⟫_ℂ).re) = fun j => ∑' i, f i j from
    funext fun j => (l j).tsum_eq.symm,s.tsum_comm]
  simp only [Function.uncurry_apply_pair,(r _).tsum_eq] at m ⊢
  exact m

end SignalRead.Extension
