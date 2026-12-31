import TorusCanonicalShearGateSignedWave

/-! # Two Einstein trajectories with opposite canonical momenta -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}

namespace Counter
open TorusAtlas.Homogeneous (datum datum_eq datum_zero datum_pure local_trajectory initialSpeed
  reading_exact)
open AntiWick.Infinite.Packet (Localized Shear.label)
open ADM.Slice.Kick (packet_start seat_localized pulse_close error_limit)

open TorusAtlas.Homogeneous (signal)
open ADM.Slice.Distinct (speed_derivative)

theorem linear_gap {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (hz : f 0 = 0) (hd : d ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), |d|/2 * |t| ≤ |f t| := by
  have hg := hf.tendsto_slope_zero.abs.eventually
    (lt_mem_nhds (half_lt_self (abs_pos.mpr hd)))
  simp only [zero_add,hz,sub_zero,smul_eq_mul,abs_mul,abs_inv] at hg
  rw [eventually_nhdsWithin_iff] at hg
  filter_upwards [hg] with t h
  by_cases ht : t = 0
  · simp [ht,hz]
  have hh := mul_le_mul_of_nonneg_right (h ht).le (abs_nonneg t)
  rwa [mul_comm |t|⁻¹,mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr ht),mul_one] at hh

theorem local_ray (w : Window u a) (j : Fin 5) :
    ∀ᶠ p in 𝓝 (0:ℝ), ∃ T ε γ, Ray u a j p T ε γ := by
  have h : Tendsto (datum s j) (𝓝 0) (𝓝 (s,0,0)) := by
    simpa only [datum_zero] using (show Continuous (datum s j) by unfold datum; fun_prop).tendsto 0
  have hm := ((continuous_snd.tendsto _).comp h).norm.eventually (gt_mem_nhds
    (show ‖((s,0,0) : TorusAtlas.State).2‖ < a/4 by simpa using
      (div_pos w.pos (by norm_num : (0:ℝ)<4))))
  filter_upwards [h.eventually u.near,hm] with p hp he
  obtain ⟨ε,γ,hγ⟩ := local_trajectory u hp (datum_pure _ _ _)
  obtain ⟨T,hT,hq⟩ := positive_segment hγ (by rw [datum_eq]) he
  exact ⟨T,ε,γ,hq,hγ.initial,hT⟩

theorem opposite_speed (u : Atlas s c) (j : Fin 5) :
    ∀ᶠ p in 𝓝[≠] (0:ℝ), initialSpeed u j p - initialSpeed u j (-p) ≠ 0 := by
  let r := (-4/c)*(2*Real.exp (-(3*s)))
  have hn : r ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) u.branch) (by positivity)
  have hd : HasDerivAt (initialSpeed u j) r 0 := speed_derivative u j
  have he : HasDerivAt (fun p => initialSpeed u j (-p)) (-r) 0 := by
    have he' : HasDerivAt (initialSpeed u j) r (-(0:ℝ)) := by rwa [neg_zero]
    simpa only [Function.comp_def,mul_neg,mul_one] using
      he'.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  have hne : r - -r ≠ 0 := by rw [sub_neg_eq_add,← two_mul];exact mul_ne_zero (by norm_num) hn
  have hg := linear_gap (hd.sub he) (by simp) hne
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with p hp hnp
  exact abs_pos.mp ((mul_pos (half_pos (abs_pos.mpr hne)) (abs_pos.mpr hnp)).trans_le hp)

#print axioms opposite_speed
#print axioms local_ray
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
