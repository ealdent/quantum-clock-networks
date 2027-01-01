import TorusShortEstimate
import TorusShortRead

/-! # Uniform small-h risk for one decoder shared by both continuations -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

open Boundary (law law_probability observed sampling)
open TorusRead (Data read_mem)
open MeasureTheory
variable {A : Family} {κ ν h v η ε : ℝ} {q : ℝ → ↥neutral} {N : ℕ}

theorem pair_mem (hc : Calibrated A κ s ν q) (hh : 0 < h) (v : ℝ) (j : Bool) :
    pair A κ s q h v j ∈ Icc 0 1 := by
  obtain ⟨hx,hy⟩ := hc.unit _ hh
  cases j
  · exact read_mem (A h) (κ/h) s (s+h*v) _ _ hx hx
  · exact read_mem (A h) (κ/h) s (s+h*v) _ _ hy hx

def observedScale (s h ν : ℝ) (w : Bool → Data N) :=
  s+h*estimate ν (observed w)

theorem risk (hc : Calibrated A κ s ν q) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v ∈ Icc 0 (halfPeriod ν), ∀ η > 0, ∀ N : ℕ, 0 < N →
      (law (pair A κ s q h v) N).real
        {w | h*((η+ε)/sensitivity ν) < |observedScale s h ν w - (s+h*v)|} ≤
        2 / (4 * (N:ℝ) * η^2) := by
  filter_upwards [self_mem_nhdsWithin,hc.limit _ (duration_pos hc.signal).le _ he]
    with h hh he' v hv η hη N hN
  change 0 < h at hh
  have hp := pair_mem hc hh v
  letI := law_probability hp N
  have hs := sampling hp hN hη
  rw [Fintype.card_bool,Nat.cast_ofNat] at hs
  refine (measureReal_mono ?_).trans hs
  intro w hw
  change η < ‖observed w - pair A κ s q h v‖
  by_contra! hn
  have hd := (estimate_error hc.signal hv (observed w)).trans (div_le_div_of_nonneg_right
    ((norm_sub_le_norm_sub_add_norm_sub _ (pair A κ s q h v) _).trans
    (add_le_add hn (he' _ hv))) (sensitivity_pos hc.signal).le)
  change h*((η+ε)/sensitivity ν) < |observedScale s h ν w - (s+h*v)| at hw
  rw [observedScale,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hh] at hw
  exact (not_le.mpr hw) (mul_le_mul_of_nonneg_left hd hh.le)

#print axioms pair_mem
#print axioms risk

end ADM.Quantum.TorusAtlas.Clip.Short
