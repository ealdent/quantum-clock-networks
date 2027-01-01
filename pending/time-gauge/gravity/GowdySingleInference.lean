import GowdySingleWindow

/-! # What a single readout predicts for the accumulated geometric observable

For each interval the outcome of our endpoint instrument, and the
alternative Born law of the accumulated mean on the launch, concentrate
near one and the same signed quantity. No joint law is used.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Set

theorem error_bounded (S : Finset ℕ) {K : Set Point} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K, geometricError (intervalCost z) S ≤ B := by
  by_cases h : K.Nonempty
  · let g := fun z : Point => min z.1.val z.2.val
    have hg : Continuous g := (continuous_subtype_val.comp continuous_fst).min
      (continuous_subtype_val.comp continuous_snd)
    obtain ⟨x,_,hx⟩ := hK.exists_isMinOn h hg.continuousOn
    have hl : 0 < g x := lt_min x.1.property x.2.property
    obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn elapsed_cont.continuousOn
    have he : ContinuousOn (fun z => quietBound (intervalCost z) S) K := by
      apply quiet_cont S hl (d:=L)
      intro z hz
      obtain ⟨hs,ht⟩ := le_min_iff.mp (show g x ≤ min z.1.val z.2.val from hx hz)
      exact ⟨hs,ht,by rw [← Real.norm_eq_abs]; exact hL z hz⟩
    have hc : ContinuousOn (fun z => geometricError (intervalCost z) S) K :=
      ((he.add (continuous_finset_sum S (fun i _ => ring_cont i)).continuousOn).div_const
        Back.period).pow 2
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨1+|B|,by positivity,fun z hz => ?_⟩
    have ht := hB z hz
    rw [Real.norm_eq_abs] at ht
    exact (le_abs_self _).trans (ht.trans ((le_abs_self B).trans (le_add_of_nonneg_left zero_le_one)))
  exact ⟨1,zero_lt_one,fun z hz => (h ⟨z,hz⟩).elim⟩

def spectralRisk (S : Finset ℕ) (z : Point) (r δ : ℝ) :=
  (measurement z.1.property z.1.property z.2.property (finiteInput S r)).real
    (outsideCost (idealGamma S z) r δ)

theorem spectral_rate (S : Finset ℕ) {K : Set Point} (hK : IsCompact K)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ∀ z ∈ K,
      spectralRisk S z r δ ≤ B / r := by
  obtain ⟨B,hB,h⟩ := error_bounded S hK
  refine ⟨2*B/δ^2 + 32*S.card,by positivity,?_⟩
  intro r hr z hz
  have hp := zero_lt_one.trans_le hr
  refine (finite_geometric_tail z.1.property z.1.property z.2.property S hr hd).trans ?_
  rw [add_div]
  refine add_le_add ?_ (div_le_div_of_nonneg_left (by positivity) hp
    (by nlinarith only [hr,sq_nonneg (r-1)] : r ≤ r^2))
  have ht := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (h z hz) hp.le) (sq_nonneg δ))
    (by positivity : (0:ℝ) ≤ 2)
  exact ht.trans_eq (by ring)

#print axioms error_bounded
#print axioms spectral_rate

end ADM.Gowdy.Single
