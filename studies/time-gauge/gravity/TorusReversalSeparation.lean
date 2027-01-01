import TorusReversalDirection
import TorusReferenceDistance

/-! # Asymptotic separation of the two reversed states -/
noncomputable section
namespace ADM.Quantum.Reversal
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Osgood Osgood.Pair Osgood.Pair.Survey
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}

open Edge (elapsed duration travel travel_unit)
open Sample (ev)
variable {v : Atlas s (-c)} {B : Set Hilbert} {δ p : ℝ} {F : End}

variable (U : Universal) (w : Window u a) (w' : Window v a)
  (ρ : TorusQuantum.Width) (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)

theorem overlap_sq {z : Hilbert} (hz : ‖z‖ = 1) (hf : Reference.Effect F)
    (ha : 1 - ev z F < δ) (hb : ev (J z) F < δ) :
    ‖⟪z,J z⟫_ℂ‖^2 < 4*δ := by
  have hj : ‖J z‖ = 1 := (J.norm_map _).trans hz
  have hc : ev z F - ev (J z) F ≤ Reference.separation z (J z) :=
    (le_abs_self _).trans (hf.contrast_abs hz hj)
  have hq := Reference.separation_sq hz hj
  nlinarith only [ha,hb,hc,hq,sq_nonneg (1-Reference.separation z (J z))]

include w w' hB hu U in
theorem separate (hk : 0 < scale s c) (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → η ≤ |t-x| →
        ‖⟪travel β ρ w h x y t,travel β ρ w' h x (J y) t⟫_ℂ‖ < ε := by
  have hδ : 0 < ε^2/4 := by positivity
  filter_upwards [direction_errors U w w' ρ hB hu hk hη hδ]
    with h hh y hy β hβ x t hx ht hxt
  rw [travel_reverse β ρ w w']
  obtain ⟨ha,hb⟩ := hh y hy β hβ x t hx ht hxt
  have hq := overlap_sq (travel_unit β ρ w h x t (hu y hy))
    (direction_effect U (Pair.level h)) ha hb
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] at hq
  exact lt_of_pow_lt_pow_left₀ 2 he.le hq

#print axioms overlap_sq
#print axioms separate

end ADM.Quantum.Reversal
