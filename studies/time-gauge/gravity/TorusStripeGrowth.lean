import TorusStripeIntrinsic

/-! # Forced growth of a nonconstant intrinsic scalar on every clock trajectory -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Homogeneous (ADMAt)
variable {γ : ℝ → State} {b : Gauge u}

theorem crest_square (p : ℝ) (x : Point) :
    eval x (diag (act (crest p) (crest p))) = 2 * (factor p * eval x (wave p))^2 := by
  rw [crest,frame_mode,block_scale,block_act,block_diag]
  simp only [map_smul,map_add,map_mul,map_zero,map_neg,cs_eval,wave_eval,smul_eq_mul]
  ring

/-- In particular at the nodes the quadratic coefficient vanishes. -/
theorem intrinsic_limit (h : ADMAt b γ 0) (hi : γ 0 = data s H p) (hp : SmallWave p)
    (x : Point) :
    Tendsto (fun t => eval x (curvature (u.z (γ t))) / t^2) (𝓝[≠] 0)
      (𝓝 (2 * (Real.exp (-(2*s)) * factor p * eval x (wave p))^2)) := by
  have hd := h.inside
  rw [hi] at hd
  have hv (i j : I) :
      Tendsto (fun t => eval x (mixedRicci (u.z (γ t)) i j) / t) (𝓝[≠] 0)
        (𝓝 (Real.exp (-(2*s)) * eval x (crest p i j))) := by
    have e := (intrinsic_rate h hi hp i j x).tendsto_slope_zero
    simpa only [hi,flat_ricci hd,Pi.zero_apply,map_zero,zero_add,sub_zero,
      smul_eq_mul,div_eq_inv_mul] using e
  have he := tendsto_finset_sum (s := Finset.univ) (fun i _ =>
    tendsto_finset_sum (s := Finset.univ) (fun j _ => (hv i j).mul (hv j i)))
  have hy : ∀ i j : I,
      Real.exp (-(2*s)) * eval x (crest p i j) * (Real.exp (-(2*s)) * eval x (crest p j i)) =
        Real.exp (-(2*s))^2 * eval x (crest p i j * crest p j i) := by
    intro i j
    rw [map_mul]; ring
  simp only [hy,← Finset.mul_sum,← map_sum] at he
  change Tendsto _ _ (𝓝 (Real.exp (-(2*s))^2 * eval x (diag (act (crest p) (crest p))))) at he
  rw [crest_square,show Real.exp (-(2*s))^2 * (2 * (factor p * eval x (wave p))^2) =
    2 * (Real.exp (-(2*s)) * factor p * eval x (wave p))^2 by ring] at he
  refine he.congr' (Eventually.of_forall fun t => ?_)
  simp only [curvature,diag,act,map_sum,map_mul,Finset.sum_div,div_mul_div_comm,pow_two]

theorem forces_intrinsic (h : ADMAt b γ 0) (hi : γ 0 = data s H p)
    (hp : SmallWave p) (hne : p ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), eval node (curvature (u.z (γ t))) <
      eval 0 (curvature (u.z (γ t))) := by
  have hn := intrinsic_limit h hi hp node
  have ha := intrinsic_limit h hi hp 0
  rw [wave_node,mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hn
  rw [wave_zero] at ha
  have he := hn.eventually_lt ha
    (mul_pos zero_lt_two (sq_pos_of_ne_zero (mul_ne_zero
      (mul_pos (Real.exp_pos _) (factor_pos _)).ne' hne)))
  filter_upwards [he,self_mem_nhdsWithin] with t ht h₀
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_ne_zero (show t ≠ 0 from h₀))).mp ht

#print axioms intrinsic_limit
#print axioms forces_intrinsic

end ADM.Quantum.TorusAtlas.Stripe
