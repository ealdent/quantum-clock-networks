import SplitGaussianPulse

/-! # Finite Bessel bounds for tests with small mutual overlaps -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Finset Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {s e τ : ℕ → ℝ} {t : ℝ}
  {U : ℕ → ℝ → Slice.Pair.Op H}


variable {R η : ℝ} {n : ℕ} {x : ℕ → H}

private theorem cross_bound (hR : 0 < R) (hη : 0 ≤ η) (y : H)
    (hx : ∀ i ∈ range n, ‖x i‖ ≤ R)
    (hc : ∀ i ∈ range n, ∀ k ∈ range n, i ≠ k → ‖⟪x i,x k⟫_ℂ‖ ≤ η)
    (i : ℕ) (hi : i ∈ range n) (k : ℕ) (hk : k ∈ range n) :
    (⟪⟪x i,y⟫_ℂ • x i,⟪x k,y⟫_ℂ • x k⟫_ℂ).re ≤
      (if k = i then R^2 * ‖⟪x i,y⟫_ℂ‖^2 else 0) + R^2 * ‖y‖^2 * η := by
  by_cases he : k = i
  · subst k
    rw [if_pos rfl,show (⟪⟪x i,y⟫_ℂ • x i,⟪x i,y⟫_ℂ • x i⟫_ℂ).re =
      ‖⟪x i,y⟫_ℂ • x i‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,norm_smul,mul_pow,mul_comm]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hx i hi) _) (sq_nonneg _)) (by positivity)
  rw [if_neg he,zero_add,inner_smul_left,inner_smul_right,←mul_assoc]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,←mul_pow,sq]
  have hh (a : ℕ) (ha : a ∈ range n) : ‖⟪x a,y⟫_ℂ‖ ≤ R * ‖y‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx a ha) (norm_nonneg _))
  exact mul_le_mul (mul_le_mul (hh i hi) (hh k hk) (norm_nonneg _) (by positivity))
    (hc i hi k hk (Ne.symm he)) (norm_nonneg _) (by positivity)

/-- A finite estimate independent of the dimension of the ambient space. -/
theorem finite_bessel (hR : 0 < R) (hη : 0 ≤ η) (y : H)
    (hx : ∀ i ∈ range n, ‖x i‖ ≤ R)
    (hc : ∀ i ∈ range n, ∀ k ∈ range n, i ≠ k → ‖⟪x i,x k⟫_ℂ‖ ≤ η) :
    (∑ i ∈ range n, ‖⟪x i,y⟫_ℂ‖^2) ≤ (R^2 + (n:ℝ)^2 * η) * ‖y‖^2 := by
  let z := ∑ i ∈ range n, ⟪x i,y⟫_ℂ • x i
  let S := ∑ i ∈ range n, ‖⟪x i,y⟫_ℂ‖^2
  have he : (⟪z,y⟫_ℂ).re = S := by
    unfold z S
    rw [sum_inner,Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [inner_smul_left,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hz : ‖z‖^2 ≤ R^2*S + (n:ℝ)^2*(R^2*‖y‖^2*η) := by
    rw [←show (⟪z,z⟫_ℂ).re = ‖z‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
    unfold z
    rw [sum_inner]
    simp only [inner_sum,Complex.re_sum]
    refine (sum_le_sum (fun i hi => sum_le_sum (cross_bound hR hη y hx hc i hi))).trans_eq ?_
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    rw [show (∑ i ∈ range n, ∑ k ∈ range n,
        if k = i then R^2 * ‖⟪x i,y⟫_ℂ‖^2 else 0) = R^2 * S by
      unfold S
      rw [Finset.mul_sum]
      exact sum_congr rfl (fun i hi => by simp [hi])]
    ring
  have hh := sq_nonneg ‖z - ((R^2:ℝ):ℂ) • y‖
  rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,
    show RCLike.re (((R^2:ℝ):ℂ) * ⟪z,y⟫_ℂ) = R^2 * (⟪z,y⟫_ℂ).re from
      Complex.re_ofReal_mul _ _,he,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hh
  change S ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < R^2 by positivity)
  nlinarith only [hh,hz]

#print axioms finite_bessel
end ADM.SplitWick.Recovery
