import TorusQuadraticMoment

/-! # Interpolation for number-truncated ladder operators -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Real (exp)
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c r t : ℝ} {A : Finset Site}
  {x y : Space} {n N d : ℕ} {μ : AllOcc}

open AntiWick.Infinite.Occupation (raised raised_sq)
variable {C D : ℝ} {xN yN : ℕ → Space}

theorem W_bound_of_tendsto (hy : Tendsto yN atTop (𝓝 y))
    (hb : ∀ N : ℕ, ‖W N (yN N)‖ ≤ C) (n : ℕ) : ‖W n y‖ ≤ C := by
  refine le_of_tendsto ((W n).continuous.continuousAt.tendsto.comp hy).norm ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg (W N (yN N)))) (hb N)
  refine hasSum_le (fun μ => ?_) (W_mass n (yN N)) (W_mass N (yN N))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_pos n μ).le
    (add_le_add_right (Nat.cast_le.mpr (min_le_min_right _ hN)) _) 2) (sq_nonneg _)

theorem W_numberTail (N n : ℕ) (x : Space) : ‖W N (numberTail n x)‖ ≤ ‖W N x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine hasSum_le (fun μ => ?_) (W_mass N _) (W_mass N x)
  rw [numberTail_apply]
  split <;> simp
  positivity

theorem W_mean (N : ℕ) (x : Space) :
    HasSum (fun μ => weight N μ * ‖x μ‖^2) (⟪x,W N x⟫_ℂ).re := by
  refine (Complex.reCLM.hasSum (lp.hasSum_inner (𝕜:=ℂ) x (W N x))).congr_fun fun μ => ?_
  change _ = (⟪x μ,W N x μ⟫_ℂ).re
  rw [RCLike.inner_apply,W_apply,mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]

private theorem W_pairing (N : ℕ) (x : Space) :
    (⟪x,W N x⟫_ℂ).re ≤ ‖x‖ * ‖W N x‖ :=
  (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))

theorem creation_interpolation (i : AllMode) (N : ℕ) (x : Space) :
    ‖creation i N 0 x‖^2 ≤ ‖x‖ * ‖W N x‖ := by
  have hi : Function.Injective (fun μ : AllOcc => i ::ₘ μ) :=
    fun _ _ h => (Multiset.cons_inj_right _).mp h
  have hs : HasSum (fun μ => ‖creation i N 0 x (i ::ₘ μ)‖^2)
      (‖creation i N 0 x‖^2) := by
    refine (hi.hasSum_iff ?_).mpr (fock_mass (creation i N 0 x))
    intro μ hμ
    have h : i ∉ μ := by
      intro hm
      obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem hm
      exact hμ ⟨ν,rfl⟩
    simp [creation_absent i N 0 x h]
  refine (hasSum_le (fun μ => ?_) hs (W_mean N x)).trans (W_pairing N x)
  rw [creation_cons,Nat.add_zero]
  split
  next h =>
    rw [weight_card h,raised_sq]
    have he : (μ.count i:ℝ) ≤ μ.card := Nat.cast_le.mpr (Multiset.count_le_card i μ)
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ‖x μ‖)]
  next =>
    simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (weight_pos N μ).le (sq_nonneg _)

theorem annihilation_interpolation (i : AllMode) (N : ℕ) (x : Space) :
    ‖annihilation i N x‖^2 ≤ ‖x‖ * ‖W N x‖ := by
  have hi : Function.Injective (fun μ : AllOcc => i ::ₘ μ) :=
    fun _ _ h => (Multiset.cons_inj_right _).mp h
  refine (hasSum_le_inj _ hi (fun μ _ => mul_nonneg (weight_pos N μ).le (sq_nonneg _))
    (fun μ => ?_) (fock_mass (annihilation i N x)) (W_mean N x)).trans (W_pairing N x)
  rw [annihilation,creation_adjoint,Nat.add_zero]
  split
  next h =>
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
    have hl := Multiset.count_le_card i μ
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [weight,Multiset.card_cons]
    exact add_le_add_right (Nat.cast_le.mpr (le_min (hl.trans h) (hl.trans (Nat.le_succ _)))) _
  next =>
    simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (weight_pos _ _).le (sq_nonneg _)

#print axioms W_bound_of_tendsto
#print axioms creation_interpolation
#print axioms annihilation_interpolation
end ADM.Quantum.Osgood.Quadratic
