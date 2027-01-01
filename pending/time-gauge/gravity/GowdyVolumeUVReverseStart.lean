import GowdyVolumeUVFlow
import GowdyVolumeUVGain
import GowdyVolumeUVDetector

/-! # The vacuum convention at an arbitrary log-area origin -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)

def fromTime (U : ℝ → ℝ → Op State) (A a b : ℝ) := U (A+a) (A+b)

def shiftPair (A w a : ℝ) (p : Pair w (A+a)) : Pair (Real.exp A*w) a where
  u t := p.u (A+t)
  v t := p.v (A+t)
  u_init := p.u_init
  v_init := p.v_init
  du t := by
    have h := (p.du (A+t)).scomp t ((hasDerivAt_id' t).const_add A)
    simpa only [Function.comp_def,one_smul] using h
  dv t := by
    have h := (p.dv (A+t)).scomp t ((hasDerivAt_id' t).const_add A)
    refine h.congr_deriv ?_
    rw [one_smul, Real.exp_add, Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  det t := p.det (A+t)

theorem vac_shift (A w a b : ℝ) :
    (solve w (A+a)).vac (A+b) = (solve (Real.exp A*w) a).vac b := by
  rw [← Pair.unique (shiftPair A w a (solve w (A+a))) (solve _ a)]
  rfl

theorem theta_shift (A w a b : ℝ) :
    theta w (A+a) (A+b) = theta (Real.exp A*w) a b := by
  rw [theta,theta,neg_add,neg_add,Real.exp_add,Real.exp_add,Real.exp_neg A]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem omega_shift (A k : ℝ) (n : ℕ) : omega (k / Real.exp A) n = Real.exp A * omega k n := by
  rw [omega,omega,div_div_eq_mul_div]
  ring

theorem delta_shift (A a b : ℝ) : delta (A+a) (A+b) = delta a b / Real.exp A := by
  rw [delta,delta,neg_add,neg_add,Real.exp_add,Real.exp_add,Real.exp_neg A]
  ring

/-- Translate the time origin in the vacuum overlap. This changes the
momentum argument, so a fixed band remains a fixed band. -/
theorem tower_vac_shift {k : ℝ} (hk : k ≠ 0) (A a b : ℝ) :
    ⟪Ω,tower k (A+a) (A+b) Ω⟫_ℂ = ⟪Ω,tower (k/Real.exp A) a b Ω⟫_ℂ := by
  have hk' : k/Real.exp A ≠ 0 := div_ne_zero hk (Real.exp_pos _).ne'
  have h := (tendsto_const_nhds (x := Ω)).inner (𝕜 := ℂ) (tower_tendsto k (A+a) (A+b) Ω)
  have h' := (tendsto_const_nhds (x := Ω)).inner (𝕜 := ℂ) (tower_tendsto (k/Real.exp A) a b Ω)
  refine tendsto_nhds_unique (h.congr' ?_) h'
  filter_upwards with J
  rw [finite_overlap hk,finite_overlap hk']
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [omega_shift,← theta_shift,← vac_shift]

theorem short_from (A K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {a b k : ℝ},
    0 < m → |a| ≤ 1 → |b| ≤ 1 → |b-a| ≤ 1/(m:ℝ) → k ≠ 0 → |k| ≤ K →
    ‖⟪Ω,tower k (A+a) (A+b) Ω⟫_ℂ - phase (-(k * (delta (A+a) (A+b) * «partial» m)))‖ ≤
      C / m := by
  obtain ⟨C,hC,hs⟩ := short_tower (K / Real.exp A)
  refine ⟨C,hC,?_⟩
  intro m a b k hm ha hb hab hk hK
  rw [tower_vac_shift hk,delta_shift,show k * (delta a b / Real.exp A * «partial» m) =
    k / Real.exp A * (delta a b * «partial» m) by ring]
  exact hs hm ha hb hab (div_ne_zero hk (Real.exp_pos _).ne') (by
    rw [abs_div,abs_of_pos (Real.exp_pos A)]
    exact div_le_div_of_nonneg_right hK (Real.exp_pos _).le)

#print axioms fromTime
#print axioms shiftPair
#print axioms vac_shift
#print axioms theta_shift
#print axioms omega_shift
#print axioms delta_shift
#print axioms tower_vac_shift
#print axioms short_from

end ADM.Gowdy.VolumeUV
