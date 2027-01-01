import TorusQuadraticMomentBase

/-! # Particle support and the cost of pair transitions -/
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

theorem W_cap (N : ℕ) (hx : ParticleCap x n) :
    ‖W N x‖ ≤ ((n:ℝ)+1) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun μ => ?_) (W_mass N x) ((fock_mass x).mul_left _)
  by_cases h : x μ = 0
  · simp [h]
  refine mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (weight_pos N μ).le ?_ 2) (sq_nonneg _)
  unfold weight
  exact add_le_add_right (Nat.cast_le.mpr ((min_le_right _ _).trans (hx μ h))) _

/-- Covers any restriction of x to occupations of number at least n. -/
theorem W_tail (hn : n ≤ N) (hx : ∀ μ, ‖y μ‖ ≤ ‖x μ‖)
    (hy : ∀ μ : AllOcc, μ.card < n → y μ = 0) :
    ((n:ℝ)+1) * ‖y‖ ≤ ‖W N x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  refine hasSum_le (fun μ => ?_) ((fock_mass y).mul_left _) (W_mass N x)
  by_cases h : μ.card < n
  · simp only [hy μ h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]; positivity
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) (hx μ) 2) (sq_nonneg _) (sq_nonneg _)
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  exact add_le_add_right (Nat.cast_le.mpr (le_min hn (le_of_not_gt h))) _

private theorem inject_pair (i : Site) :
    Function.Injective (fun μ : AllOcc => Pair.left i ::ₘ Pair.right i ::ₘ μ) :=
  fun _ _ h => (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h)

theorem linkScale_le_card (i : Site) (μ : AllOcc) :
    linkScale i μ ≤ (μ.card:ℝ)+1 := by
  have hb (j : AllMode) : Real.sqrt ((μ.count j:ℝ)+1) ≤ Real.sqrt ((μ.card:ℝ)+1) :=
    Real.sqrt_le_sqrt (add_le_add_right (Nat.cast_le.mpr (Multiset.count_le_card _ _)) _)
  unfold linkScale
  exact (mul_le_mul (hb _) (hb _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

theorem link_W (i : Site) (N : ℕ) (x : Space) : ‖link i N x‖ ≤ ‖W N x‖ := by
  have hs : HasSum (fun μ => ‖link i N x (Pair.left i ::ₘ Pair.right i ::ₘ μ)‖^2)
      (‖link i N x‖^2) := by
    refine ((inject_pair i).hasSum_iff ?_).mpr (fock_mass (link i N x))
    intro μ hμ
    rcases link_cases i μ with h|⟨ν,rfl⟩
    · simp [h N x]
    · exact (hμ ⟨ν,rfl⟩).elim
  refine le_of_sq_le_sq (hasSum_le (fun μ => ?_) hs (fock_mass _)) (norm_nonneg _)
  rw [link_cons]
  split
  next h =>
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ linkScale i μ by unfold linkScale; positivity),
      W_apply_norm,weight_card (by omega : μ.card ≤ N)]
    exact pow_le_pow_left₀ (by unfold linkScale; positivity)
      (mul_le_mul_of_nonneg_right (linkScale_le_card i μ) (norm_nonneg _)) _
  next => simp

theorem adjoint_link_W (i : Site) (N : ℕ) (x : Space) :
    ‖(link i N).adjoint x‖ ≤ ‖W N x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine hasSum_le_inj _ (inject_pair i) (fun _ _ => sq_nonneg _) (fun μ => ?_)
    (fock_mass _) (fock_mass _)
  rw [link_adjoint]
  split
  next h =>
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ linkScale i μ by unfold linkScale; positivity),W_apply_norm]
    refine pow_le_pow_left₀ (by unfold linkScale; positivity)
      (mul_le_mul_of_nonneg_right ((linkScale_le_card i μ).trans ?_) (norm_nonneg _)) 2
    simp only [weight,Multiset.card_cons]
    exact add_le_add_right (Nat.cast_le.mpr (le_min (by omega) (by omega))) _
  next => simp

#print axioms W_cap
#print axioms W_tail
#print axioms link_W
#print axioms adjoint_link_W
end ADM.Quantum.Osgood.Quadratic
