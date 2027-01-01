import TorusStripeReadSmear

/-! # Gaussian tails on every power scale above the coherent width -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode embed neutral)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site}
open Osgood
open AntiWick (Invariant turn)
open AntiWick.Infinite.Packet.Chart (canonical)
open AntiWick.Infinite
variable {α : Labels} {D : Detector} {P : Probe (Mode S)}
  {f : Labels → ℝ} {g : (Mode S → ℂ) → ℝ} {r : ℝ}

namespace Atom
theorem vanish {b : ℝ} (hb : 0 < b) : Tendsto (fun h : ℝ => h ^ b) (𝓝[>] 0) (𝓝 0) := by
  have he := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto
  rw [Real.zero_rpow hb.ne'] at he
  exact he.mono_left nhdsWithin_le_nhds

theorem tail {d A C b : ℝ} (hd : 0 < d) (hA : 0 < A) (hC : 0 < C)
    (hb : b < 1/2) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), A * Real.exp (-((d * h ^ b) ^ 2 / 2) / h) ≤
      C * h^n * (h ^ b) ^ 2 := by
  have hg : 0 < 1-2*b := by linarith
  have hp : 0 < d ^ 2 / 2 := by positivity
  have hlim := ((vanish hg).const_mul (Real.log A - Real.log C)).sub
    ((tendsto_log_mul_rpow_nhdsGT_zero hg).const_mul ((n:ℝ)+2*b))
  rw [mul_zero,mul_zero,sub_zero] at hlim
  filter_upwards [self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds hp)] with h hh hx
  have ht : 0 < h := hh
  have hr := Real.rpow_pos_of_pos ht b
  have e : (h ^ b)^2 * h ^ (1 - 2*b) = h := by
    rw [sq,← Real.rpow_add ht,← Real.rpow_add ht]
    rw [show b+b+(1-2*b) = 1 by ring,Real.rpow_one]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne',Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_mul hC.ne' (by positivity),
    Real.log_pow,Real.log_pow,Real.log_rpow ht,mul_pow]
  push_cast
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos ht (1-2*b))).mp
  have he : -(d ^ 2 * (h ^ b)^2 / 2) / h * h ^ (1 - 2*b) = -(d ^ 2/2) := by
    rw [div_mul_eq_mul_div,neg_mul,div_mul_eq_mul_div,mul_assoc,e]
    field_simp
  rw [add_mul,he]
  linarith

end Atom

#print axioms Atom.vanish
#print axioms Atom.tail

end ADM.Quantum.TorusAtlas.Stripe
