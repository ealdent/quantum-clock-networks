import TorusGravitonBand

/-! # Second moment of a single signed scale observation on an axial band -/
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

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

def timeNoise (s c : ℝ) (n : ℕ) : ℝ :=
  (1 / (n:ℝ)^8 + (2 / |scale s c|) / (n:ℝ))^2 + ((n:ℝ)+1)⁻¹ / 2

theorem timeNoise_zero (s c : ℝ) : Tendsto (timeNoise s c) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => 1 / (n:ℝ)^8) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 8 ≠ 0)).comp hn)
  have hd : Tendsto (fun n : ℕ => (2 / |scale s c|) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) hn).inv_tendsto_atTop
  simpa only [timeNoise,zero_add,zero_pow (by decide : 2 ≠ 0),zero_div] using
    (((h.add hd).pow 2).add (hi.div_const 2))

theorem time_error {n : ℕ} (hn : 0 < n) (hc : c ≠ 0) {ψ : ℝ → Hilbert}
    (hp : Precise s c a (band n) n ψ) (ht : |t| ≤ a) (hx : ‖ψ t‖ = 1) :
    ‖reader n (ψ t) - (Sample.signal t:ℂ) • ψ t‖ ^ 2 ≤ timeNoise s c n := by
  have hr (i : Site) (hi : i ∈ band n) :
      ‖down i n (ψ t) - (Sample.signal t:ℂ) • ψ t‖ ≤
        1 / (n:ℝ)^8 + (2 / |scale s c|) / n := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (v (gain s c i) t • ψ t) _).trans
      (add_le_add (hp i hi t ht) ?_)
    rw [← sub_smul,norm_smul,hx,mul_one]
    exact at_high_freq hc s hn (band_freq hi).1 t
  have h := average_cost (B:=fun i => down i n) (f:=fun _ => (Sample.signal t:ℂ))
    (band_ne n) hx (fun i _ => down_norm i n)
    (fun _ _ _ _ hne => down_commute hne n n) hr
  rw [mean_const (band_ne n),Complex.ofReal_re,band_card,Nat.cast_add,Nat.cast_one] at h
  exact h

#print axioms timeNoise_zero
#print axioms time_error

end ADM.Quantum.Osgood.Pair
