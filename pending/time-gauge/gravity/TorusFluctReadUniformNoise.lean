import TorusFluctReadNoise

/-! # Uniform finite-tolerance inversion at positive h -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open scoped Topology Uniformity ComplexConjugate
set_option maxHeartbeats 500000
variable {a T h t s ε δ : ℝ} {R : Family}

def tolerance (a T ε : ℝ) := min (noiseRange a T) (minRate a T * ε / noiseGain a T) / 2

theorem tolerance_pos (ha : a ≠ 0) (T : ℝ) (hε : 0 < ε) : 0 < tolerance a T ε :=
  half_pos (lt_min (noiseRange_pos ha T)
    (div_pos (mul_pos (minRate_pos ha T) hε) (noiseGain_pos a T)))

theorem Approx.decoder (H : Approx a T R) (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∀ p : ℝ × ℝ,
      dist p (readPair R h t) ≤ tolerance a T ε →
        floorP a T ≤ p.1 ∧ Real.exp (-(3*T))/2 ≤ 1 - 3 * recover p / a ∧ |decode a p - t| < ε := by
  filter_upwards [H.pair_uniform _ (tolerance_pos ha T hε)] with h hh t ht p hp
  have hd := (dist_triangle_right p (entries (solution a) t) (readPair R h t)).trans_lt
    (add_lt_add_of_le_of_lt hp (hh t ht))
  rw [tolerance,add_halves,lt_min_iff] at hd
  obtain ⟨hx,hy,hb⟩ := decode_error ha ht hd.1.le
  exact ⟨hx,hy,(mul_lt_mul_iff_right₀ (minRate_pos ha T)).mp
    (hb.trans_lt ((lt_div_iff₀' (noiseGain_pos a T)).mp hd.2))⟩

theorem Approx.decode_noise (H : Approx a T R) (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∀ p : ℝ × ℝ,
      dist p (readPair R h t) ≤ δ →
        floorP a T ≤ p.1 ∧ Real.exp (-(3*T))/2 ≤ 1 - 3 * recover p / a ∧ |decode a p - t| < ε :=
  ⟨_,tolerance_pos ha T hε,H.decoder ha ε hε⟩

theorem Approx.decode_uniform (H : Approx a T R) (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → |decode a (readPair R h t) - t| < ε := by
  filter_upwards [H.decoder ha ε hε] with h hh t ht
  exact (hh t ht _ ((dist_self _).trans_le (tolerance_pos ha T hε).le)).2.2

theorem Approx.discrimination (H : Approx a T R) (ha : a ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s t : ℝ, |s| ≤ T → |t| ≤ T → ∀ p : ℝ × ℝ,
      resolution a T * |t-s| ≤ dist p (readPair R h t) + dist p (readPair R h s) := by
  filter_upwards [H.pair_gain ha] with h hh s t hs ht p
  exact (hh s t hs ht).trans (dist_triangle_left _ _ p)

#print axioms tolerance_pos
#print axioms Approx.decoder
#print axioms Approx.decode_noise
#print axioms Approx.decode_uniform
#print axioms Approx.discrimination

end ADM.Quantum.Osgood.Fluct
