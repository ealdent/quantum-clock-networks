import TorusMovingSpeed

/-! # A smooth reference with fixed finite spectral support has finite speed -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E K : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : Input} {γ : ℝ → Input}


namespace Segment
variable (q : Segment u a T ε γ)
include q

private theorem band_continuous (b : Band) :
    ContinuousOn (fun t => magBand (clockJet u (γ t)) b) (Icc (-T) T) := by
  intro r hr
  have h := q.in_time (abs_le.mpr hr)
  have hd : ContinuousAt (fun t => clockJet u (γ t)) r :=
    (clockJet_smooth (q.solution r h).1).continuousAt.comp (q.smooth r h).continuousAt
  have he (v : Input) : ContinuousAt (fun t => |clockJet u (γ t) v|) r :=
    (hd.clm_apply continuousAt_const).abs
  exact (((he _).add (he _)).add ((he _).add (he _))).continuousWithinAt

/-- Only the reference Hamiltonian differential is assumed to have finite
wave support. The chart, test space and quantum evolution remain unrestricted. -/
theorem speed_of_finite (hf : ∃ S : Finset Site, ∀ t, |t| ≤ T →
    ∀ i ∉ S, magBand (clockJet u (γ t)) (.inr i) = 0) :
    ∃ V, Speed u T γ V := by
  obtain ⟨S,hs⟩ := hf
  let G (t : ℝ) := ∑ g : Fin 5, magBand (clockJet u (γ t)) (.inl g)
  let W (t : ℝ) := ∑ i ∈ S, speedSum u (γ t) i
  have hg : ContinuousOn G (Icc (-T) T) :=
    continuousOn_finset_sum _ fun g _ => q.band_continuous (.inl g)
  have hw : ContinuousOn W (Icc (-T) T) := by
    refine continuousOn_finset_sum S fun i _ => ?_
    exact continuousOn_const.mul ((q.band_continuous (.inr i)).div_const _)
  have hK : IsCompact (Icc (-T) T) := isCompact_Icc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f:=fun r => G r + W r) (hg.add hw)
  have hb (r : ℝ) (hr : |r| ≤ T) : G r + W r ≤ max 1 C :=
    (le_abs_self _).trans ((hC r (abs_le.mp hr)).trans (le_max_right _ _))
  have hG (r : ℝ) : 0 ≤ G r := Finset.sum_nonneg fun _ _ => magBand_nonneg _ _
  have hW (r : ℝ) : 0 ≤ W r := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (div_nonneg (magBand_nonneg _ _) (LatticeAtlas.envelope_pos _).le)
  refine ⟨max 1 C,le_max_left _ _,?_,?_⟩
  · intro r hr g
    have h : magBand (clockJet u (γ r)) (.inl g) ≤ G r :=
      Finset.single_le_sum (f:=fun j => magBand (clockJet u (γ r)) (.inl j))
        (fun _ _ => magBand_nonneg _ _) (Finset.mem_univ g)
    exact h.trans ((le_add_of_nonneg_right (hW r)).trans (hb r hr))
  · intro r hr
    refine ⟨W r,hasSum_sum_of_ne_finset_zero (s:=S) ?_,
      (le_add_of_nonneg_left (hG r)).trans (hb r hr)⟩
    intro i hi
    rw [speedSum,hs r hr i hi,zero_div,mul_zero]

#print axioms speed_of_finite

end Segment
end ADM.Quantum.Motion.Moving
