import TorusStripeReadSmooth

/-! # A first variation that does not require solving the Einstein evolution -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site}

open EinsteinKinetic (MatJet scaled_b scaled_connection T_scale)

def calibration (s H p : ℝ) := H^2 * Real.exp s * factor p * p^2

theorem calibration_pos (u : Atlas s (-4*H)) (hn : p ≠ 0) : 0 < calibration s H p := by
  have := branch u
  have := factor_pos p
  unfold calibration
  positivity

/-- The derivative is independent of the momentum jet. -/
theorem launch_variation (hd : Ball s u.t (data s H p)) (hp : SmallWave p)
    {γ : ℝ → State} (hi : γ 0 = data s H p) (ht : ContDiffAt ℝ ∞ γ 0)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), (γ t).1 = s)
    (hx : ∀ᶠ t in 𝓝 (0:ℝ), (γ t).2.1 = t • rate p) :
    HasDerivAt (fun r => reading u (γ r)) (calibration s H p) 0 := by
  have hy : Ball s u.t (γ 0) := hi.symm ▸ hd
  have hm : MatJet (fun t => (g (u.core (γ t))).q) (frame (rate p)) := by
    intro i j
    apply (JetVariation.line (delta i j) (frame (rate p) i j)).congr
    filter_upwards [ht.continuousAt.eventually hy.nhds,hx] with t h ht'
    rw [u.metric,u.X_eq h,ht',map_smul]
    rfl
  have hr := normalized_ricci (F:=fun t => u.core (γ t)) (by dsimp only; rw [hi,core hd]) hm
  have hc := joint_path (integrand_joint hy) ht
  have hz : mixedRicci (u.z (γ 0)) = 0 := by rw [hi,flat_ricci hd]
  obtain ⟨b⟩ := gauge_exists u
  have he : dt (fun r => integrand u (γ r)) 0 =
      (2 * H^2 * Real.exp s * factor p) • wave p ^ 2 := by
    apply eval_ext
    intro x
    rw [map_smul,map_pow,smul_eq_mul,← local_value,← form_launch b hd hp,← hi]
    apply (hc.pointwise x).unique
    simp only [integrand,diag,act,map_smul,smul_eq_mul,map_sum,map_mul]
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    have hd₁ : HasDerivAt (fun t => eval x (mixedRicci (u.z (γ t)) i j))
        (eval x ((Real.exp (-(2*s)) • crest p) i j)) 0 := by
      rw [Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul]
      apply (((hr i j).base.pointwise x).const_mul (Real.exp (-(2*s)))).congr_of_eventuallyEq
      filter_upwards [hs] with t h
      rw [Atlas.z,h,mixedRicci,scaled_connection,scaled_b,scale_act,EinsteinKinetic.size,← T_scale]
      simp only [mixedRicci,Pi.smul_apply,map_smul,smul_eq_mul]
    have hh := hd₁.mul ((joint_path (form_joint hy j i) ht).pointwise x)
    rw [hz,Pi.zero_apply,Pi.zero_apply,map_zero,zero_mul,add_zero] at hh
    simpa only [Pi.smul_apply,map_smul,smul_eq_mul] using hh
  have hc' := hc.average
  rw [he,map_smul,wave_mass,smul_eq_mul,mass] at hc'
  have heq : 2 * H^2 * Real.exp s * factor p * (p^2/2) = calibration s H p := by unfold calibration; ring
  rw [heq] at hc'
  exact hc'

theorem line_variation (hd : Ball s u.t (data s H p)) (hp : SmallWave p)
    (v : Coord) : HasDerivAt (fun t : ℝ => reading u (data s H p + t • (0,rate p,v)))
      (calibration s H p) 0 := by
  apply launch_variation hd hp (by simp) (by fun_prop)
  · exact Eventually.of_forall fun t => by simp [data]
  · exact Eventually.of_forall fun t => by simp [data]

#print axioms calibration_pos
#print axioms launch_variation
#print axioms line_variation

end ADM.Quantum.TorusAtlas.Stripe
