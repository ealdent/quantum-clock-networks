import TorusGravitonDrift

/-! # Uniform signal limit even for elapsed intervals approaching zero -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

theorem phaseBias_zero (s c a : ℝ) : Tendsto (phaseBias s c a) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 4*launchRate s c^2 / (n:ℝ)^5) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun n : ℕ => (spanLag s c a^2 + 4*Real.pi) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [phaseBias,mul_zero,zero_add] using
    (ht.const_mul (1+exp a)).add (hu.const_mul (launchRate s c^2/4))

theorem drift_uniform (s : ℝ) (hc : c ≠ 0) (a : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ a →
      |(1-exp (-t))*phaseSignal s c n t - drift s c t| < δ := by
  have hp : Tendsto (fun n : ℕ => 2*spanLag s c a/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => (n:ℝ)^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hq.eventually (eventually_ge_atTop |launchRate s c|),
    hp.eventually (gt_mem_nhds Real.pi_pos),(phaseBias_zero s c a).eventually (gt_mem_nhds hd)]
    with n hn hd' hl he t ht
  exact (phase_bias hc ht hn hd' hl.le).trans_lt he

#print axioms phaseBias_zero
#print axioms drift_uniform

end ADM.Quantum.Osgood.Pair
