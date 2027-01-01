import TorusStripeRate
import TorusStripeMean

/-! # Direct calibration on the stripe data -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf Axis path riemann start)
open Homogeneous (ADMAt)
open Helix (constField eval_constField)
variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u} {F : ℝ → Leaf}

open Local (JointAt)
set_option maxRecDepth 3000

theorem joint_path {τ : ℝ} {W : State → R} (hw : JointAt (γ τ) W)
    (hr : ContDiffAt ℝ ∞ γ τ) : JointSmooth (fun r => W (γ r)) τ := by
  intro x
  have hm : ContDiffAt ℝ ∞ (fun y : ℝ × Point => (γ y.1,y.2)) (τ,x) :=
    (hr.comp (τ,x) contDiffAt_fst).prodMk contDiffAt_snd
  exact ((hw x).contDiffAt (n := ∞)).comp (τ,x) hm

theorem local_value (s H p : ℝ) (x : Point) :
    H * eval x (diag (act (Real.exp (-(2*s)) • crest p)
        (Real.exp (3*s) • expansion H p))) =
      2 * H^2 * Real.exp s * factor p * eval x (wave p)^2 := by
  rw [crest,frame_mode,expansion]
  simp only [block_scale,block_act,block_diag,map_smul,map_mul,map_add,map_one,map_zero,
    map_neg,map_sub,map_pow,smul_eq_mul,cs_eval,wave_eval]
  have he : Real.exp (-(2*s)) * Real.exp (3*s) = Real.exp s := by
    rw [← Real.exp_add,show -(2*s)+3*s = s by ring]
  rw [← he]
  ring

theorem entry_rate (h : ADMAt b γ 0) (hi : γ 0 = data s H p) (hp : SmallWave p)
    (ht : ContDiffAt ℝ ∞ γ 0) (x : Point) (i j : I) :
    HasDerivAt (fun t => eval x (mixedRicci (u.z (γ t)) i j) *
      eval x (secondForm u (γ t) j i))
      (eval x ((Real.exp (-(2*s)) • crest p) i j) *
       eval x (secondForm u (γ 0) j i)) 0 := by
  have hc := joint_path (form_joint h.inside j i) ht
  have e := (intrinsic_rate h hi hp i j x).mul (hc.pointwise x)
  have he : mixedRicci (u.z (γ 0)) = 0 := by rw [hi,flat_ricci (hi ▸ h.inside)]
  rw [he,Pi.zero_apply,Pi.zero_apply,map_zero,zero_mul,add_zero] at e
  simpa only [Pi.smul_apply,map_smul,smul_eq_mul] using e

theorem integrand_rate (h : ADMAt b γ 0) (hi : γ 0 = data s H p) (hp : SmallWave p)
    (ht : ContDiffAt ℝ ∞ γ 0) (x : Point) :
    HasDerivAt (fun t => eval x (integrand u (γ t)))
      (2 * H^2 * Real.exp s * factor p * eval x (wave p)^2) 0 := by
  have hd := h.inside
  rw [hi] at hd
  rw [← local_value,← form_launch b hd hp,← hi]
  simp only [integrand,diag,act,map_smul,smul_eq_mul,map_sum,map_mul]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact entry_rate h hi hp ht x i j

theorem rate_average (h : ADMAt b γ 0) (hi : γ 0 = data s H p) (hp : SmallWave p)
    (ht : ContDiffAt ℝ ∞ γ 0) :
    avg (dt (fun r => integrand u (γ r)) 0) = H^2 * Real.exp s * factor p * p^2 := by
  have hc := joint_path (integrand_joint h.inside) ht
  have he : dt (fun r => integrand u (γ r)) 0 =
      (2 * H^2 * Real.exp s * factor p) • wave p ^ 2 := by
    apply eval_ext; intro x
    rw [map_smul,map_pow,smul_eq_mul]
    exact (hc.pointwise x).unique (integrand_rate h hi hp ht x)
  rw [he,map_smul,wave_mass,smul_eq_mul,mass]
  ring

theorem reading_rate (h : ADMAt b γ 0) (hi : γ 0 = data s H p) (hp : SmallWave p)
    (ht : ContDiffAt ℝ ∞ γ 0) :
    HasDerivAt (fun r => reading u (γ r)) (H^2 * Real.exp s * factor p * p^2) 0 := by
  rw [← rate_average h hi hp ht]
  exact (joint_path (integrand_joint h.inside) ht).average

theorem reading_clock (h : ADMAt b γ 0) (hi : γ 0 = data s H p) (hp : SmallWave p)
    (hne : p ≠ 0) (ht : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ γ t) :
    ∃ ε > (0:ℝ), StrictMonoOn (fun r => reading u (γ r)) (Ioo (-ε) ε) := by
  have hd : ∀ᶠ t in 𝓝 0, Ball s u.t (γ t) :=
    ht.self_of_nhds.continuousAt.eventually h.inside.nhds
  apply mean_monotone (w := fun r => integrand u (γ r))
  · filter_upwards [hd,ht] with t ht₁ ht₂
    exact joint_path (integrand_joint ht₁) ht₂
  rw [rate_average h hi hp ht.self_of_nhds]
  have hH := branch u
  have hl := factor_pos p
  positivity

#print axioms reading_rate
#print axioms reading_clock

end ADM.Quantum.TorusAtlas.Stripe
