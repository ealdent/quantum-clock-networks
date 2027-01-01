import TorusGravitonRun
import TorusGravitonBias
import TorusGravitonJoint
import TorusGravitonDecode

/-! # The same two commuting instruments work throughout each nonlinear chart -/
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

open AntiWick.Infinite (vacuum_unit)
variable {n l : ℕ} {h C D : ℝ} {ψ : ℝ → Hilbert}

open TorusAtlas.Clip.Boundary (particles)
variable {h₀ : ℝ} {X : ℝ → ℝ → Hilbert}

theorem bands_ready (w : Window u a) (ρ : TorusQuantum.Width)
    (hx : x ∈ particles) (hu : ‖x‖ = 1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < level h ∧
      ∀ β : ScaleTT.Frame, Matched s β →
        Precise s c a (band (level h)) (level h) (run β ρ w x h) ∧
        Precise s c a (wedge (level h)) (level h) (run β ρ w x h) := by
  obtain ⟨D,_,hD⟩ := finite_quiet hx hu
  have hn : Tendsto (fun h => (level h:ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp level_limit
  filter_upwards [level_limit.eventually (rapid_on w ρ hx hu hD 8),
    level_limit.eventually (eventually_gt_atTop 0),hn.eventually (eventually_gt_atTop D),
    Ioc_mem_nhdsGT (pow_pos (inv_pos.mpr (allowance_positive s)) 2),level_price]
    with l he hL hD' hsmall hprice
  refine ⟨hL,fun β hm => ?_⟩
  have h1 : (1:ℝ) ≤ level l := by exact_mod_cast hL
  have h5 : (level l:ℝ) ≤ (level l:ℝ)^5 := le_self_pow₀ h1 (by decide)
  have h := he l hsmall.1 hsmall.2 hprice β hm
  constructor
  · intro i hi
    obtain ⟨hb,hu',_⟩ := band_freq hi
    exact h i (hD'.trans_le hb) (by linarith only [hu',h5,h1])
  · intro i hi
    exact h i ((hD'.trans_le h5).trans_le (wedge_freq hi).1) (wedge_freq hi).2

def timeMeter (h : ℝ) : End := reader (level h)
def speedMeter (h : ℝ) : End := phaseMeter (level h)

theorem finite_errors (w : Window u a) (ρ : TorusQuantum.Width)
    (hx : x ∈ particles) (hu : ‖x‖ = 1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β → ∀ t : ℝ, |t| ≤ a →
      let y := run β ρ w x h t
      ‖timeMeter h y - (Sample.signal t:ℂ) • y‖ ^ 2 ≤ timeNoise s c (level h) ∧
      ‖(amplifier (level h):ℂ) • speedMeter h y -
        (phaseSignal s c (level h) t:ℂ) • y‖ ^ 2 ≤ phaseNoise (level h) := by
  filter_upwards [bands_ready w ρ hx hu] with h hh β hm t ht
  obtain ⟨hb,hw⟩ := hh.2 β hm
  have hy := (run_norm β ρ w x h t).trans hu
  exact ⟨time_error hh.1 u.branch hb ht hy,phase_error hh.1 hw ht hy⟩

theorem finite_accurate (w : Window u a) (ρ : TorusQuantum.Width)
    (hx : x ∈ particles) (hu : ‖x‖ = 1) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β → ∀ t : ℝ, |t| ≤ a →
      let y := run β ρ w x h t
      ‖timeMeter h y - (Sample.signal t:ℂ) • y‖ < ε ∧
      ‖(amplifier (level h):ℂ) • speedMeter h y -
        (phaseSignal s c (level h) t:ℂ) • y‖ < ε := by
  have he := gt_mem_nhds (pow_pos hε 2)
  filter_upwards [finite_errors w ρ hx hu,((timeNoise_zero s c).comp level_limit).eventually he,
    (phaseNoise_zero.comp level_limit).eventually he] with h hh ha hb β hm t ht
  obtain ⟨h1,h2⟩ := hh β hm t ht
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hε.le (h1.trans_lt ha),
    lt_of_pow_lt_pow_left₀ 2 hε.le (h2.trans_lt hb)⟩

#print axioms bands_ready
#print axioms finite_errors
#print axioms finite_accurate

end ADM.Quantum.Osgood.Pair
