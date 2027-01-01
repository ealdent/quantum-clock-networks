import TorusMovingSlopeCalc

/-! # Uniform blockwise derivatives of the moving energy on the clipped chart -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open LatticeCharge (Site idx)
open TorusAtlas (Atlas weaken shearUnit wave)
open TorusAtlas.Clip (Window domain)
open Osgood
open LatticeAtlas (envelope envelope_pos)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

variable {s c a T ε D B L C t E K : ℝ} {u : Atlas s c}
  {d z v : Input} {γ : ℝ → Input}

namespace Segment

/-- The comparison uses only the two-sided value estimate on the double
domain. The detector itself only needs to be smooth on the original one. -/
theorem slope (q : Segment u a T ε γ) (w : Window u a) (hk : 1 ≤ K)
    (hu : ∀ d ∈ domain s (2*a), ∀ z ∈ domain s (2*a), d.1 = z.1 →
      0 ≤ energy u d z ∧ energy u d z ≤ K * strength d z ^ 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : ℝ) (d : Input), |t| ≤ T → d.1 = s+t → d ∈ domain s a →
      let L := energyJet (detector u T ε γ) (weaken d)
      let E := energy u d (γ t)
      (∀ j : Fin 5, magBand L (.inl j) ≤ C * sqrt E) ∧
      ∀ i : Site, envelope (idx i 0) * magBand L (.inr i) ≤
        C * (E + TensorForm.K (idx i 0)^4 * envelope (idx i 0)^2) := by
  obtain ⟨D,hD,hbound⟩ := q.range w
  let C := max 1 (max (2 * slopeShear a D K) (4 * slopeWave a K))
  refine ⟨C,le_max_left _ _,?_⟩
  intro t d ht hs hd L E
  have he : 0 ≤ E := (hu _ (slope_expand w.pos.le hd) _
    (slope_expand w.pos.le (q.in_domain ht)) (hs.trans (q.scale_at ht).symm)).1
  have hed : E ≤ D := by
    have h := hbound d hd
    rw [q.detector_at ht hs] at h
    exact h.trans (div_le_self (zero_le_one.trans hD) (Real.one_le_exp zero_le_one))
  constructor
  · intro j
    have hq : |L (shearQ j)| ≤ slopeShear a D K * sqrt E :=
      shear_slope_bound w.pos hk he hD hed (q.slope_axis w hk hu hd ht hs rfl
        (shearQ_norm j) (fun r => by rw [mul_one]; exact shearQ_strength j d r))
    have hp : |L (shearP j)| ≤ slopeShear a D K * sqrt E :=
      shear_slope_bound w.pos hk he hD hed (q.slope_axis w hk hu hd ht hs rfl
        (shearP_norm j) (fun r => by rw [mul_one]; exact shearP_strength j d r))
    have hc : 2 * slopeShear a D K ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    rw [shear_mag]
    refine (add_le_add hq hp).trans ?_
    rw [← add_mul,← two_mul]
    exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  intro i
  let P := E + TensorForm.K (idx i 0)^4 * envelope (idx i 0)^2
  have hq (k : Fin 2) : |L (storedQ i k)| ≤ slopeWave a K * P :=
    wave_slope_bound w.pos hk he i (q.slope_axis w hk hu hd ht hs rfl
      (storedQ_norm i k) (fun r => by
        exact (storedQ_strength i k d r).trans_eq (by ring)))
  have hp (k : Fin 2) : |L (storedP i k)| ≤ slopeWave a K * P :=
    wave_slope_bound w.pos hk he i (q.slope_axis w hk hu hd ht hs rfl
      (storedP_norm i k) (fun r => by
        exact (storedP_strength i k d r).trans_eq (by ring)))
  have hc : 4 * slopeWave a K ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [stored_mag]
  refine (add_le_add (add_le_add (hq 0) (hq 1)) (add_le_add (hp 0) (hp 1))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (show 0 ≤ P by unfold P; positivity))
  exact le_of_eq (by ring)

#print axioms slope

end Segment

end ADM.Quantum.Motion.Moving
