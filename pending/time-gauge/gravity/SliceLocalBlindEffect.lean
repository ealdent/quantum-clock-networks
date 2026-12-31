import SliceLocalBlind

/-! # A single fiber vector and a slope-local frozen anomaly -/
noncomputable section
namespace ADM.Slice.Local
open Filter Pair
open Sample.Binary (ratio ratio_mul response response_coord metric_of_response coord)
open Cone (timeForm timeForm_normal timeForm_space pull pull_space)
open scoped Topology
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1300000

variable {f g : Frame} {z : Jet} {l : Cov} {F : Bool → Frame}

open Sample.Binary (unsharp_vector probe site inclined inclined_good inclined_origin pulse_slope)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : Jet → Op E} {h : ℝ}

/-- Continuity is only required along slopes at the marked event. No
uniform lower bound or positivity is assumed on the effect. -/
theorem blind_effect (hz : z ∈ Multi.common F) (hd : (F false).g z.1 ≠ (F true).g z.1)
    (hp : ContinuousAt (fun L : J => P (z.1,L)) z.2)
    (hu : P z - P z * P z ≠ 0) :
    ∃ ψ : E, ∃ᶠ L in 𝓝 z.2,
      (P (z.1,L) - P (z.1,L) * P (z.1,L)) ψ ≠ 0 ∧ (z.1,L) ∈ Multi.common F ∧
      ∃ k : Fin 3, ∃ m : V →L[ℝ] ℝ, m ((F false).n (z.1,L)) = m ((F true).n (z.1,L)) ∧
        m (L (response (F false) (F true) (z.1,L) (coord k))) ≠ 0 := by
  obtain ⟨ψ,hψ⟩ := unsharp_vector (P z) hu
  have ht : ContinuousAt (fun L : J => (P (z.1,L) - P (z.1,L)*P (z.1,L)) ψ) z.2 :=
    (hp.sub (hp.mul hp)).clm_apply continuousAt_const
  exact ⟨ψ,blind_on hz hd (ht.eventually (eventually_ne_nhds hψ))⟩

/-- At each selected slope the binary coefficient is held fixed when evaluating
the operator commutator. This statement does not differentiate the weight. -/
theorem blind_frozen (i₀ : Bool) (hh : h ≠ 0)
    (hz : z ∈ Multi.common F) (hd : (F false).g z.1 ≠ (F true).g z.1)
    (hp : ContinuousAt (fun L : J => P (z.1,L)) z.2)
    (hu : P z - P z * P z ≠ 0) :
    ∃ ψ : E, ∃ᶠ L in 𝓝 z.2, (z.1,L) ∈ Multi.common F ∧
      ∃ k : Fin 3, ∃ m : V →L[ℝ] ℝ, m ((F false).n (z.1,L)) = m ((F true).n (z.1,L)) ∧
        (Multi.anomaly F i₀ (P (z.1,L)) h (regular_one site) (regular_zero site)
          (regular_pulse site (k,false)) (regular_zero site)
          (probe (Multi.chart F i₀) (inclined (z.1,L)) (x:=0) (by simp [site]) m ψ)).val
            (inclined (z.1,L)) ≠ 0 := by
  obtain ⟨ψ,ht⟩ := blind_effect hz hd hp hu
  refine ⟨ψ,ht.mono ?_⟩
  rintro L ⟨hψ,hl,k,m,hm,hk⟩
  refine ⟨hl,k,m,hm,?_⟩
  rw [Multi.anomaly_probe F i₀ h _ (inclined_good (f:=Multi.chart F i₀) hl),
    pulse_slope,inclined_origin]
  exact neg_ne_zero.mpr (smul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))
    (smul_ne_zero (Complex.ofReal_ne_zero.mpr hk) hψ))

#print axioms blind_effect
#print axioms blind_frozen
end ADM.Slice.Local
