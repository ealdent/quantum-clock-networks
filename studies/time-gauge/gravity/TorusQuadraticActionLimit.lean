import TorusQuadraticActionBase

/-! # Recovering vector identities from controlled matrix elements -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open Pair (waveDen waveNum gain)

theorem fullAnnihilate_of_cap (j : AllMode) (hx : ParticleCap x n) :
    fullAnnihilate j x = annihilation j n x := by
  obtain ⟨C,hC⟩ := regular_of_cap hx
  refine tendsto_nhds_unique (annihilation_strong j
    (tendsto_const_nhds (x:=x)) hC) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with N hN
  exact (Heisenberg.annihilation_agree j hx hN).symm

theorem fullCreate_of_cap (j : AllMode) (hx : ParticleCap x n) :
    fullCreate j x = creation j n 0 x := by
  obtain ⟨C,hC⟩ := regular_of_cap hx
  refine tendsto_nhds_unique (creation_strong j
    (tendsto_const_nhds (x:=x)) hC) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with N hN
  exact (Heisenberg.creation_agree j hx hN).symm

theorem fullCreate_pair (j : AllMode) (hx : regular x) (hy : regular y) :
    ⟪x,fullCreate j y⟫_ℂ = conj ⟪y,fullAnnihilate j x⟫_ℂ := by
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := hy
  rw [← raiseEntry_eq j x hD,← lowerEntry_eq j y hC]
  rfl

namespace Action

theorem ext (U : Space ≃ₗᵢ[ℂ] Space) {v w : Space}
    (h : ∀ x : Space, regular x → ⟪U x,v⟫_ℂ = ⟪x,w⟫_ℂ) :
    v = U w := by
  apply U.symm.injective
  rw [U.symm_apply_apply]
  apply lp.ext
  funext μ
  rw [← basis_left,← basis_left,← U.inner_map_map (basis AllMode μ) (U.symm v),
    U.apply_symm_apply]
  exact h _ (regular_basis μ)

/-- The boundary shell estimate suffices when both inputs lie in the
number domain. The strong limits of the two ladder vectors may be tested
against the evolving family, with no finite mode support assumption. -/
theorem from_estimate {f g : ℕ → ℂ} {u v : ℂ} (hf : Tendsto f atTop (𝓝 u))
    (hg : Tendsto g atTop (𝓝 v)) (hx : regular x) (hy : regular y)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ N : ℕ, 8 ≤ N → ‖f N - g N‖ ≤
      C * ‖W N x‖ * ‖W N y‖ / Real.sqrt ((N:ℝ)+1)) : u = v := by
  obtain ⟨X,hX⟩ := hx
  obtain ⟨Y,hY⟩ := hy
  have hX' := (norm_nonneg _).trans (hX 0)
  have hlim : Tendsto (fun N : ℕ => Real.sqrt ((N:ℝ)+1)) atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    obtain ⟨k,hk⟩ := exists_nat_gt (r^2)
    filter_upwards [eventually_ge_atTop k] with N hN
    refine (le_abs_self r).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hk.le.trans
      ((Nat.cast_le.mpr hN).trans (le_add_of_nonneg_right zero_le_one)))
  refine sub_eq_zero.mp (tendsto_nhds_unique (hf.sub hg)
    (squeeze_zero_norm' ?_ (hlim.const_div_atTop (C*X*Y))))
  filter_upwards [eventually_ge_atTop 8] with N hN
  refine (h N hN).trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hX N) hC)
    (hY N) (norm_nonneg _) (by positivity)

theorem lower_tendsto (s c : ℝ) (A : Finset Site) (j : AllMode) (r t : ℝ)
    (x : Space) (hy : regular y) :
    Tendsto (fun N => ⟪(corePath s c A N).evolve 1 r t x,
      annihilation j N ((corePath s c A N).evolve 1 r t y)⟫_ℂ) atTop
        (𝓝 ⟪propagate s c A r t x,fullAnnihilate j (propagate s c A r t y)⟫_ℂ) := by
  obtain ⟨C,hC⟩ := cutoff_regular s c A r t hy
  exact (cutoff_tendsto s c A r t x).inner (annihilation_strong j
    (cutoff_tendsto s c A r t y) hC)

#print axioms fullAnnihilate_of_cap
#print axioms fullCreate_of_cap
#print axioms fullCreate_pair
#print axioms from_estimate
#print axioms lower_tendsto

end Action

end ADM.Quantum.Osgood.Quadratic
