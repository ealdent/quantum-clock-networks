import SliceProperExactEvents

/-! # Quantitative proper-time lower bounds for finite shifted mean -/
noncomputable section
namespace ADM.Slice.Proper
open Set Filter Pair Resolve GroupLaw
open Confidence
open scoped Topology InnerProductSpace
open Quantum.Motion (Launch)
open Quantum.TorusAtlas (Atlas Gauge)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

variable {s c a p T ε t r d e L B : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}
variable {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {U : ℝ → Op E} {v : E} {M : Event.Measurement ℝ E} {D : Detector ι E}
variable (q : Launch u a j p T ε γ) (b : Gauge u)
include q

/-- The same state-independent tradeoff holds for pair-dependent tests
at every strictly positive tolerance below half the actual proper span. -/
theorem binary_tradeoff (hu : GroupLaw U) (hl : Lower U L) (hv : ‖v‖ = 1)
    (hb : MeanBound U L v B) (hd : 0 < d) (hL : 2*d < spanTime b γ T)
    (h : BinaryRecords b γ U v T d e) :
    let R := coordinateRadius b γ T d
    Real.exp (-(2*(Real.pi*R*T/(T-4*R))*B)) + (max 0 (1-2*e))^2 ≤ 1 := by
  obtain ⟨_,hT,hp⟩ := radius_bounds q b hd.le hL
  exact Harmonic.tradeoff hu hl hv hb (hp hd) hT (pairs_of_binary q b h)

/-- The cost is conjugate to the group parameter. No group law in
the nonlinearly reparameterized proper time is needed. -/
theorem event_logarithmic (hu : GroupLaw U) (hl : Lower U L) (hv : ‖v‖ = 1)
    (hb : MeanBound U L v B) (hd : 0 < d) (hL : 2*d < spanTime b γ T)
    (he : e ≤ 1/2) (h : EventRecords b γ U M v T d e) :
    let R := coordinateRadius b γ T d
    Real.log (1/(4*e*(1-e))) / (2*(Real.pi*R*T/(T-4*R))) ≤ B := by
  obtain ⟨_,hT,hp⟩ := radius_bounds q b hd.le hL
  exact Harmonic.logarithmic hu hl hv hb (hp hd) hT he (pairs_of_events q b hu hv h)

theorem records_logarithmic (hu : GroupLaw U) (hl : Lower U L) (hv : ‖v‖ = 1)
    (hb : MeanBound U L v B) (hd : 0 < d) (hL : 2*d < spanTime b γ T)
    (he : e ≤ 1/2) (h : Records b γ U D v T d e) :
    let R := coordinateRadius b γ T d
    Real.log (1/(4*e*(1-e))) / (2*(Real.pi*R*T/(T-4*R))) ≤ B :=
  event_logarithmic q b hu hl hv hb hd hL he ((discrete_records b).mpr h)

/-- A simpler finite-detector bound using just the lower lapse estimate.
The numerical threshold is 4d < slow(c) T. -/
theorem logarithmic (hu : GroupLaw U) (hl : Lower U L) (hv : ‖v‖ = 1)
    (hb : MeanBound U L v B) (hd : 0 < d) (hT : 4*d < slow c*T)
    (he : e ≤ 1/2) (h : Records b γ U D v T d e) :
    (slow c*T - 4*d)*Real.log (1/(4*e*(1-e))) / (2*Real.pi*d*T) ≤ B := by
  have hm := (rates u.branch).1
  have hT' : 4*(d/slow c) < T := by
    rwa [← mul_div_assoc,div_lt_iff₀ hm,mul_comm T]
  have hp := ((Event.discrete_reads _).mpr (reverse q b h)).pairs hu hv
  have hh := Harmonic.logarithmic hu hl hv hb (div_pos hd hm) hT' he hp
  refine le_trans (le_of_eq ?_) hh
  have ht := q.duration
  have hn := sub_pos.mpr hT'
  field_simp

#print axioms binary_tradeoff
#print axioms event_logarithmic
#print axioms records_logarithmic
#print axioms logarithmic
end ADM.Slice.Proper
