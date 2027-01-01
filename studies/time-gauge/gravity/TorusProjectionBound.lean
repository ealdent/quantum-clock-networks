import TorusAntiWickLattice

/-! # A polynomial lower bound for a neutral coherent coefficient -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
set_option synthInstance.maxSize 2500

private theorem exp_step (n : ℕ) :
    (n:ℝ)^(n+1) ≤ Real.exp (-1) * (↑(n+1):ℝ)^(n+1) := by
  rw [← div_le_iff₀ (by positivity),← div_pow,
    show (n:ℝ) / ↑(n+1) = 1 - 1 / ↑(n+1) by push_cast; field_simp; ring]
  exact Real.one_sub_div_pow_le_exp_neg (by simp)

/-- The Poisson mass at a positive integer mean n is at least 1 / (4n). -/
private theorem factorial_bound {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial:ℝ) ≤ 4 * Real.exp (-(n:ℝ)) * (n:ℝ)^(n+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := exp_step 1
    norm_num at h ⊢
    linarith
  | succ n _ ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ _ (n+1)]
    calc
      _ ≤ (↑(n+1):ℝ) * (4 * Real.exp (-(n:ℝ)) * (Real.exp (-1) * (↑(n+1):ℝ)^(n+1))) :=
        mul_le_mul_of_nonneg_left
          (ih.trans (mul_le_mul_of_nonneg_left (exp_step n) (by positivity))) (by positivity)
      _ = _ := by
        rw [show -(↑(n+1):ℝ) = -(n:ℝ) + (-1) by push_cast; ring,Real.exp_add]
        ring

private theorem poisson_lower (n : ℕ) :
    1 ≤ 4 * ((n:ℝ)+1) * (Real.exp (-(n:ℝ)) * ((n:ℝ)^n / n.factorial)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  calc
    _ ≤ 4 * Real.exp (-(n:ℝ)) * (n:ℝ)^(n+1) := factorial_bound hn
    _ = 4 * (n:ℝ) * (Real.exp (-(n:ℝ)) * (n:ℝ)^n) := by rw [pow_succ]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

/-- Occupy every mode n times. The two circular signs cancel at each site. -/
theorem coefficient_lower {S : Finset LatticeCharge.Site} (z : TorusQuantum.Mode S → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (n : ℕ) :
    ∃ μ : TorusQuantum.Occ S, TorusQuantum.momentum μ = 0 ∧
      1 ≤ (4*((n:ℝ)+1))^(Fintype.card (TorusQuantum.Mode S)) *
        ‖coherent (Real.sqrt (n:ℝ) • z) μ‖^2 := by
  let μ : TorusQuantum.Occ S := n • (Finset.univ : Finset (TorusQuantum.Mode S)).val
  refine ⟨μ,?_,?_⟩
  · funext j
    rw [TorusQuantum.momentum,Multiset.map_nsmul,Multiset.sum_nsmul]
    change n • (∑ i : TorusQuantum.Mode S, TorusQuantum.component j i) = (0:ℝ)
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [TorusQuantum.component,ScaleTT.component]
  · have hr (i : TorusQuantum.Mode S) : ‖(Real.sqrt (n:ℝ) • z) i‖^2 = (n:ℝ) := by
      rw [Pi.smul_apply,norm_smul,hz,mul_one,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
    rw [coherent_apply,phi_squared]
    simp only [hr,μ,Multiset.count_nsmul,Multiset.count_univ,mul_one,
      Finset.sum_const,Finset.prod_const,Finset.card_univ,nsmul_eq_mul,← mul_neg,
      Real.exp_nat_mul,← mul_pow]
    exact one_le_pow₀ (poisson_lower n)

#print axioms coefficient_lower

end ADM.Quantum.AntiWick.Infinite.Ray
