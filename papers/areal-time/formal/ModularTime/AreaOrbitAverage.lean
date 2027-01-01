import ModularTime.AreaOrbitCosine
import Mathlib.NumberTheory.ZetaValues

/-! A time average replaces the square of a sum of magnitudes by
the sum of squares, also for Hilbert-space valued coefficients. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset MeasureTheory
set_option maxHeartbeats 1400000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Finset ℕ} {k : ℕ}

def signal (s : Finset ℕ) (k : ℕ) (θ : ℕ → ℝ) (v : ℕ → H) (t : ℝ) : H :=
  ∑ j ∈ s, wave (k*j) (θ j) t • v j

theorem mean_square (hs : ∀ j ∈ s, 0 < j) (hk : 0 < k)
    (θ : ℕ → ℝ) (v : ℕ → H) :
    (∫ t in (0:ℝ)..π, ‖signal s k θ v t‖^2) = π/2 * ∑ j ∈ s, ‖v j‖^2 := by
  let F := fun (i j : ℕ) (t : ℝ) =>
    (wave (k*i) (θ i) t * wave (k*j) (θ j) t) * inner ℝ (v i) (v j)
  have hf (i j : ℕ) : Continuous (F i j) :=
    ((wave_cont _ _).mul (wave_cont _ _)).mul continuous_const
  have he (t : ℝ) : ‖signal s k θ v t‖^2 = ∑ i ∈ s, ∑ j ∈ s, F i j t := by
    rw [← real_inner_self_eq_norm_sq,signal,sum_inner]
    apply sum_congr rfl
    intro i _
    rw [inner_sum]
    exact sum_congr rfl fun j _ => by
      rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  have hi (i : ℕ) (_ : i ∈ s) :
      IntervalIntegrable (fun t => ∑ j ∈ s, F i j t) volume 0 π :=
    (continuous_finset_sum s (fun j _ => hf i j)).intervalIntegrable _ _
  simp_rw [he]
  rw [intervalIntegral.integral_finset_sum hi,mul_sum]
  refine sum_congr rfl fun i h => ?_
  rw [intervalIntegral.integral_finset_sum (f:=F i) fun j _ => (hf i j).intervalIntegrable _ _]
  rw [sum_eq_single_of_mem i h]
  · unfold F
    rw [intervalIntegral.integral_mul_const,wave_pair (Nat.mul_pos hk (hs _ h))
      (Nat.mul_pos hk (hs _ h))]
    simp [real_inner_self_eq_norm_sq]
  intro j h' hn
  have hne : k*i ≠ k*j := fun h => hn (Nat.eq_of_mul_eq_mul_left hk h).symm
  unfold F
  rw [intervalIntegral.integral_mul_const,wave_pair (Nat.mul_pos hk (hs _ h))
    (Nat.mul_pos hk (hs _ h')),if_neg hne,zero_mul]

theorem reciprocal (s : Finset ℕ) :
    ∑ j ∈ s, (1/(j:ℝ))^2 ≤ π^2/6 := by
  simp_rw [div_pow,one_pow]
  rw [← hasSum_zeta_two.tsum_eq]
  exact hasSum_zeta_two.summable.sum_le_tsum s (fun _ _ => by positivity)

omit [InnerProductSpace ℝ H] in
theorem weighted_square (hs : ∀ j ∈ s, 0 < j) (v : ℕ → H) :
    ‖∑ j ∈ s, v j‖^2 ≤ π^2/6 * ∑ j ∈ s, j^2 * ‖v j‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2).trans ?_
  have he : ∑ j ∈ s, ‖v j‖ = ∑ j ∈ s, (1/(j:ℝ))*(j*‖v j‖) := by
    refine sum_congr rfl fun j hj => ?_
    have hp : (j:ℝ) ≠ 0 := by exact_mod_cast (hs _ hj).ne'
    field_simp
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul (reciprocal s) ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  simp only [mul_pow,le_refl]

end ModularTime.Gowdy.Typical
