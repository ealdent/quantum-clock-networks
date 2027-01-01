import TorusStripeSplit

/-! # Solving the unprojected scalar and vector equations exactly -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open LatticeLift (kin flux flux_flat flux_scale_right pair_rate rate_pair)
open LatticeChart (scalarEq vectorEq)
open Helix (constField eval_constField)

theorem flat_weight : (g (flat 0)).w = 1 := by
  simpa only [HJ.origin_volume,one_mul] using (g (flat 0)).volume

theorem bare_trace (p : ℝ) : pair (delta : Tensor R) (bare p) = -(wave p ^ 2) := by
  rw [bare,block_trace]
  apply eval_ext; intro x
  rw [map_add,map_add,map_zero,map_sub,map_sub,map_neg,map_smul,smul_eq_mul,map_neg]
  ring

theorem bare_norm (p : ℝ) : pair (bare p) (bare p) =
    (2:ℝ) • wave p ^2 + (1/2:ℝ) • wave p ^4 := by
  rw [bare,block_pair]
  apply eval_ext; intro x
  simp only [map_smul,smul_eq_mul,map_mul,map_add,map_sub,map_neg,map_zero,map_pow]
  ring

theorem trial_trace (s H p : ℝ) : pair (delta : Tensor R) (trial s H p) =
    (H * Real.exp s) • -(wave p ^ 2) := by rw [trial,pair_rate,bare_trace]

theorem kinetic (s H p : ℝ) :
    kin delta (trial s H p) (trial s H p) =
      (2 * (H * Real.exp s)^2) • wave p ^ 2 := by
  rw [kin,delta_both,trial_trace,trial,pair_rate,rate_pair,bare_norm]
  apply eval_ext; intro x
  simp only [map_smul,smul_eq_mul,map_mul,map_add,map_sub,map_neg,map_pow,
    show eval x (half R) = 1/2 from rfl]
  ring

theorem scalar (s H p : ℝ) :
    scalarEq (flat 0) ((2/(-4*H))*Real.exp (-s)) (trial s H p) = 0 := by
  rw [scalarEq,flat_q,flat_weight,Metric.ric,HJ.origin_ricci,pair_zero,mul_zero,sub_zero,
    one_mul,trial_trace,kinetic,smul_smul,Real.exp_neg]
  apply eval_ext; intro x
  rw [map_sub,map_smul,map_smul,map_zero,map_neg,smul_eq_mul,smul_eq_mul]
  by_cases hH : H = 0
  · simp [hH]
  field_simp [hH]
  ring

theorem bare_div (p : ℝ) : divT chart (bare p) = 0 := by
  have h (i : I) (hi : i ≠ 0) : chart.d i (wave p ^ 2) = 0 := by
    rw [pow_two,Derivation.leibniz,wave_transverse p hi]
    simp
  funext i
  fin_cases i <;> simp [divT,bare,block,Fin.sum_univ_three,Derivation.map_smul,
    h 1 (by decide),h 2 (by decide),wave_transverse p (show (1:I) ≠ 0 by decide),
    wave_transverse p (show (2:I) ≠ 0 by decide)]

theorem flux_zero (s H p : ℝ) (i : I) : flux delta (trial s H p) i = 0 := by
  rw [trial,flux_scale_right,flux_flat (bare_sym p),bare_div]
  simp

theorem vector (s H p : ℝ) (i : I) : vectorEq (flat 0) (trial s H p) i = 0 := by
  rw [vectorEq,flat_q,flux_zero,LatticeExact.center]
  simp

#print axioms scalar
#print axioms vector

end ADM.Quantum.TorusAtlas.Stripe
