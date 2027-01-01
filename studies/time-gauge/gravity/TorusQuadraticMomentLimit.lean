import TorusQuadraticMomentLimitVector

/-! # Passing actual Galerkin matrix elements to the full ladder kernels -/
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

open AntiWick (basis basis_right)

/-- Matrix coefficient of the untruncated annihilation operator. -/
def lowerEntry (i : AllMode) (x y : Space) : ℂ :=
  ∑' μ : AllOcc, conj (x μ) * ((Real.sqrt ((μ.count i:ℝ)+1):ℂ) * y (i ::ₘ μ))

def raiseEntry (i : AllMode) (x y : Space) : ℂ := conj (lowerEntry i y x)

theorem lower_sum (i : AllMode) (x : Space) (hb : ∀ N : ℕ, ‖W N y‖ ≤ C) :
    HasSum (fun μ : AllOcc => conj (x μ) *
      ((Real.sqrt ((μ.count i:ℝ)+1):ℂ) * y (i ::ₘ μ))) ⟪x,fullAnnihilate i y⟫_ℂ := by
  refine ((innerSL ℂ x).hasSum (fullAnnihilate_sum i hb)).congr_fun fun μ => ?_
  rw [innerSL_apply,inner_smul_right,basis_right,mul_comm]

theorem raise_sum (i : AllMode) (x : Space) (hb : ∀ N : ℕ, ‖W N y‖ ≤ C) :
    HasSum (fun μ : AllOcc => conj (x (i ::ₘ μ)) *
      ((Real.sqrt ((μ.count i:ℝ)+1):ℂ) * y μ)) ⟪x,fullCreate i y⟫_ℂ := by
  refine ((innerSL ℂ x).hasSum (fullCreate_sum i hb)).congr_fun fun μ => ?_
  rw [innerSL_apply,inner_smul_right,basis_right,mul_comm]

theorem lowerEntry_eq (i : AllMode) (x : Space) (hb : ∀ N : ℕ, ‖W N y‖ ≤ C) :
    lowerEntry i x y = ⟪x,fullAnnihilate i y⟫_ℂ :=
  (lower_sum i x hb).tsum_eq

theorem raiseEntry_eq (i : AllMode) (x : Space) (hb : ∀ N : ℕ, ‖W N y‖ ≤ C) :
    raiseEntry i x y = ⟪x,fullCreate i y⟫_ℂ := by
  have h : HasSum (fun μ : AllOcc => conj (y μ) *
      ((Real.sqrt ((μ.count i:ℝ)+1):ℂ) * x (i ::ₘ μ))) (conj ⟪x,fullCreate i y⟫_ℂ) := by
    refine (raise_sum i x hb).star.congr_fun fun μ => ?_
    rw [Complex.star_def,map_mul,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
    ring
  rw [raiseEntry,lowerEntry,h.tsum_eq,starRingEnd_self_apply]

theorem annihilation_limit (i : AllMode) (hx : Tendsto xN atTop (𝓝 x))
    (hy : Tendsto yN atTop (𝓝 y)) (hb : ∀ N : ℕ, ‖W N (yN N)‖ ≤ C) :
    Tendsto (fun N => ⟪xN N,annihilation i N (yN N)⟫_ℂ) atTop (𝓝 (lowerEntry i x y)) := by
  rw [lowerEntry_eq i x (W_bound_of_tendsto hy hb)]
  exact hx.inner (annihilation_strong i hy hb)

theorem creation_limit (i : AllMode) (hx : Tendsto xN atTop (𝓝 x))
    (hy : Tendsto yN atTop (𝓝 y)) (hb : ∀ N : ℕ, ‖W N (yN N)‖ ≤ C) :
    Tendsto (fun N => ⟪xN N,creation i N 0 (yN N)⟫_ℂ) atTop (𝓝 (raiseEntry i x y)) := by
  rw [raiseEntry_eq i x (W_bound_of_tendsto hy hb)]
  exact hx.inner (creation_strong i hy hb)

/-- The common second-moment hypothesis is exactly the domain condition for
the total particle number (a sufficient condition for each individual ladder). -/
theorem W_domain (y : Space) :
    (∃ C : ℝ, ∀ N : ℕ, ‖W N y‖ ≤ C) ↔
      Summable (fun μ : AllOcc => ((μ.card:ℝ)+1)^2 * ‖y μ‖^2) := by
  let f := fun μ : AllOcc => ((μ.card:ℝ)+1)^2 * ‖y μ‖^2
  have hf (μ : AllOcc) : 0 ≤ f μ := by unfold f; positivity
  constructor
  · rintro ⟨C,hb⟩
    refine summable_of_sum_le (c:=C^2) hf fun S => ?_
    let N := S.sup Multiset.card
    have hs : ∑ μ ∈ S, f μ = ∑ μ ∈ S, (weight N μ)^2 * ‖y μ‖^2 := by
      refine Finset.sum_congr rfl fun μ hm => ?_
      rw [weight_card (show μ.card ≤ N from Finset.le_sup (f:=Multiset.card) hm)]
    rw [hs]
    exact ((W_mass N y).summable.sum_le_tsum S
      (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
        (((W_mass N y).tsum_eq).le.trans (pow_le_pow_left₀ (norm_nonneg _) (hb N) 2))
  · intro hs
    refine ⟨Real.sqrt (∑' μ, f μ),fun N => ?_⟩
    refine Real.le_sqrt (norm_nonneg _) (tsum_nonneg hf) |>.mpr
      (hasSum_le (fun μ => ?_) (W_mass N y) hs.hasSum)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_pos _ _).le
      (add_le_add_right (Nat.cast_le.mpr (min_le_right _ _)) _) 2) (sq_nonneg _)

#print axioms W_domain
#print axioms lower_sum
#print axioms raise_sum
#print axioms annihilation_limit
#print axioms creation_limit
end ADM.Quantum.Osgood.Quadratic
