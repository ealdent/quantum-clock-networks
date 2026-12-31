import TorusCanonicalLimit

/-! # Uniform matrix elements on the full unit ball of growing wave sets. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TwoPoint (between)
variable {s c a : ℝ} {u : Atlas s c}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (A : Finset Site) (β : ScaleTT.Frame) (r t : Reading a)

variable {ρ w} {S : ℝ → Finset Site} {K : Set ↥neutral} {ε : ℝ}

/-- Uniform over the full norm ball on a moving finite set. Even the
occupation dependence of the measurement can vary with the quantum scale. -/
theorem Fits.unit_ball (fit : Fits ρ w S) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ r t : Reading a, ∀ x ∈ K, ∀ y ∈ K, ∀ P : End, Supported (S h) P → ‖P‖ ≤ 1 →
        ‖⟪y,observe (experiment ρ w (S h) (atPlanck β h) r t) P x⟫_ℂ -
          ⟪y,observe (beam s c r t) P x⟫_ℂ‖ < ε := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let B := |M|+1
  have hb (x) (hx : x ∈ K) : ‖x‖ ≤ B :=
    (hM _ hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hB : 0 < B := by unfold B; positivity
  let η := ε/(2*B)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [fit.2 K hK η hη] with h hh β hm r t x hx y hy P hp hc
  refine (response_estimate ρ w _ _ _ _ hp x y).trans_lt ?_

  have h₁ : ‖P‖ * ‖x‖ ≤ B :=
    (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hb _ hx)
  have h₂ := mul_lt_mul_of_pos_right (hh β hm r t y hy) hB
  have h₃ := (mul_le_of_le_one_left (show 0 ≤ mismatch ρ w (S h) (atPlanck β h) r t x from
      norm_nonneg _) hc).trans_lt (hh β hm r t x hx)
  refine (add_lt_add
    ((mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans_lt h₂)
    ((mul_le_mul_of_nonneg_right (hb y hy)
      (mul_nonneg (norm_nonneg P) (norm_nonneg _))).trans_lt
        (mul_lt_mul_of_pos_left h₃ hB))).trans_eq ?_
  unfold η
  field_simp
  ring

#print axioms Fits.unit_ball

end ADM.Quantum.Osgood.Quadratic.Canonical
