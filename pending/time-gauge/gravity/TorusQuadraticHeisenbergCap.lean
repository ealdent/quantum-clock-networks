import TorusQuadraticHeisenbergEstimate

/-! # Uniform error on whole particle-capped balls -/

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

namespace Heisenberg

theorem annihilation_agree (j : AllMode) (hy : ParticleCap y m) (hm : m ≤ N) :
    annihilation j N y = annihilation j m y := by
  apply lp.ext
  funext μ
  simp only [annihilation,creation_adjoint,Nat.add_zero]
  by_cases hz : y (j ::ₘ μ) = 0
  · simp [hz]
  have h := hy _ hz
  rw [Multiset.card_cons] at h
  rw [if_pos (by omega),if_pos (by omega)]

theorem creation_agree (j : AllMode) (hy : ParticleCap y m) (hm : m ≤ N) :
    creation j N 0 y = creation j m 0 y := by
  apply lp.ext
  funext μ
  by_cases hj : j ∈ μ
  · obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem hj
    by_cases hz : y ν = 0
    · simp [creation_cons,raised,hz]
    have hν := hy ν hz
    rw [creation_cons,creation_cons,if_pos (by omega),if_pos (by omega)]
  rw [creation_absent _ _ _ _ hj,creation_absent _ _ _ _ hj]

theorem prediction_agree (s c : ℝ) (i : Site) (b : Bool) (x : Space) (t : ℝ)
    (hy : ParticleCap y m) (hm : m ≤ N) :
    prediction s c i b N x y t = prediction s c i b m x y t := by
  rw [prediction,prediction,annihilation_agree _ hy hm,creation_agree _ hy hm]

private theorem gain_nonzero (s : ℝ) (hc : c ≠ 0) (i : Site) : gain s c i ≠ 0 := by
  have hi : 0 < siteFreq i := TensorForm.K_pos _
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) hc) (Real.exp_pos _).ne') hi.ne'

/-- The constant is independent of the two input vectors, including the
locations of their occupied momenta. No finite mode support is required. -/
theorem cap (s : ℝ) (hc : c ≠ 0) (a : ℝ) (hi : i ∈ A) (n m : ℕ) :
    ∃ C > (0:ℝ), ∀ N : ℕ, 8 ≤ N → m ≤ N → ∀ (b : Bool) (x y : Space) (t : ℝ),
      ParticleCap x n → ParticleCap y m → |t| ≤ a →
      ‖lower s c A i b N x y t - prediction s c i b m x y t‖ ≤
        C * |t| * ‖x‖ * ‖y‖ / Real.sqrt ((N:ℝ)+1) := by
  obtain ⟨C,hC,h⟩ := weighted a hi (gain_nonzero s hc i)
  refine ⟨C*((n:ℝ)+1)*((m:ℝ)+1),by positivity,fun N hN hm b x y t hx hy ht => ?_⟩
  rw [← prediction_agree s c i b x t hy hm]
  refine (h N hN b x y t ht).trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (W_cap N hx) (by positivity))
    (W_cap N hy) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- One choice of cutoff works for both signs, every time, and every pair of
unit-ball input vectors with the specified particle caps. -/
theorem uniform (s : ℝ) (hc : c ≠ 0) (a : ℝ) (hi : i ∈ A) (n m : ℕ)
    (X Y : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (b : Bool) (x y : Space) (t : ℝ),
      ParticleCap x n → ParticleCap y m → ‖x‖ ≤ X → ‖y‖ ≤ Y → |t| ≤ a →
      ‖lower s c A i b N x y t - prediction s c i b m x y t‖ < ε := by
  obtain ⟨C,hC,h⟩ := cap s hc a hi n m
  have hlim : Tendsto (fun N : ℕ => Real.sqrt ((N:ℝ)+1)) atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    obtain ⟨k,hk⟩ := exists_nat_gt (r^2)
    filter_upwards [eventually_ge_atTop k] with N hN
    refine (le_abs_self r).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hk.le.trans
      ((Nat.cast_le.mpr hN).trans (le_add_of_nonneg_right zero_le_one)))
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop m,
    (hlim.const_div_atTop (C*a*X*Y)).eventually (gt_mem_nhds hε)]
    with N hN hm hsmall b x y t hx hy hX hY ht
  have ha := (abs_nonneg t).trans ht
  have hx' := (norm_nonneg _).trans hX
  refine (h N hN hm b x y t hx hy ht).trans_lt (lt_of_le_of_lt ?_ hsmall)
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left ht hC.le) hX (norm_nonneg _) (by positivity))
    hY (norm_nonneg _) (by positivity)) (Real.sqrt_nonneg _)

#print axioms cap
#print axioms uniform
end Heisenberg

end ADM.Quantum.Osgood.Quadratic
