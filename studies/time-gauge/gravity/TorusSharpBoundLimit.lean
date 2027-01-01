import TorusSharpBoundSeries

/-! # The critical inverse-square tail is excluded -/
noncomputable section
namespace ADM.Quantum.Sharp
open NormalField ShearLift
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 220000

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {P U : Op D} {h M : ℝ}

open Filter
open scoped Topology

/-- Apply monotonicity only on the terminal half of each partial sum. -/
theorem weighted_limit {m : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n) (ha : Antitone m)
    (hs : Summable (fun n : ℕ => ((n:ℝ)+1) * m n)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * m n) atTop (𝓝 0) := by
  let f (n : ℕ) := ((n:ℝ)+1) * m n
  let F (n : ℕ) := ∑ k ∈ Finset.range n, f k
  have ht : Tendsto F atTop (𝓝 (∑' n, f n)) := hs.hasSum.tendsto_sum_nat
  have hd : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    le_of_eq (map_div_atTop_eq_nat 2 (by norm_num))
  have hu : Tendsto (fun n : ℕ => 4 * (F (n+1) - F (n/2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,mul_zero] using
      ((ht.comp (tendsto_add_atTop_nat 1)).sub (ht.comp hd)).const_mul 4
  apply squeeze_zero (fun n => mul_nonneg (sq_nonneg _) (hm n)) _ hu
  intro n
  let d := n+1-n/2
  have he : F (n+1) - F (n/2) = ∑ k ∈ Finset.range d, f (n/2+k) := by
    rw [sub_eq_iff_eq_add,add_comm _ (F (n/2))]
    unfold F
    rw [← Finset.sum_range_add,show n/2+d = n+1 by unfold d; omega]
  have hc : ((n:ℝ)+1)/2 ≤ (d:ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n+1 ≤ d * 2 by unfold d; omega)
  rw [he,← div_le_iff₀' (show (0:ℝ)<4 by norm_num)]
  calc
    _ = (((n:ℝ)+1)/2) * (((n:ℝ)+1)/2 * m n) := by ring
    _ ≤ (d:ℝ) * (((n:ℝ)+1)/2 * m n) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (hm n))
    _ = ∑ _k ∈ Finset.range d, ((n:ℝ)+1)/2 * m n := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have h₁ : ((n:ℝ)+1)/2 ≤ ((n/2+k : ℕ):ℝ)+1 := by
        rw [div_le_iff₀ (by norm_num)]
        exact_mod_cast (show n+1 ≤ (n/2+k+1)*2 by omega)
      exact mul_le_mul h₁ (ha (show n/2 + k ≤ n by unfold d at hk'; omega)) (hm n)
        (by positivity)

theorem moment_limit (hh : 0 < h) (x : D) (y : E)
    (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U) (ccr : actAt h P U = 1)
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (ha : Antitone m)
    (mom : ∀ n : ℕ, ⟪j x,j ((U^n) x)⟫_ℂ = (m n : ℂ)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * m n) atTop (𝓝 0) :=
  weighted_limit hm ha (moment_series hh x y ad u ccr m hm ha mom).1

theorem normalized_limit (hh : 0 < h) (x : D) (y : E)
    (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U) (ccr : actAt h P U = 1) (a : ℝ) (hM : 0 < M)
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (ha : Antitone m)
    (mom : ∀ n : ℕ, ⟪j x,j (((normalize a M U)^n) x)⟫_ℂ = (m n : ℂ)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * m n) atTop (𝓝 0) :=
  weighted_limit hm ha (normalized_series hh x y ad u ccr a hM m hm ha mom).1

#print axioms weighted_limit
#print axioms moment_limit
#print axioms normalized_limit

end ADM.Quantum.Sharp
