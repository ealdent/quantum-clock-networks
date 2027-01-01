import SliceProperExactGeometry
import SliceProperMeter
import SliceHarmonic

/-! # Measurements of elapsed normal proper time on an Einstein launch -/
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

/-- A single real-valued measurement calibrated in signed normal proper time.
The unitary parameter is still the original scale coordinate. -/
def EventRecords (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (U : ℝ → Op E)
    (M : Event.Measurement ℝ E) (v : E) (T d e : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ T/4 → 1-e ≤ Event.success M d (τ b γ t) (U t v)

/-- A separate binary experiment can be selected for each proposed pair.
Both guesses are weighted equally and use the same binary effect. -/
def BinaryRecords (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (U : ℝ → Op E)
    (v : E) (T d e : ℝ) : Prop :=
  ∀ r t : ℝ, |r| ≤ T/4 → |t| ≤ T/4 → 2*d < |τ b γ t - τ b γ r| →
    ∃ A : Event.Test E, 1 - A.accept (U r v) + A.accept (U t v) ≤ 2*e

variable (q : Launch u a j p T ε γ) (b : Gauge u)

theorem discrete_records :
    EventRecords b γ U (Event.discrete D) v T d e ↔ Records b γ U D v T d e := by
  simp only [EventRecords,Records,Event.discrete_success]

theorem binary_of_events (hu : GroupLaw U) (hv : ‖v‖ = 1)
    (h : EventRecords b γ U M v T d e) : BinaryRecords b γ U v T d e := by
  intro r t hr ht hrt
  exact ⟨_, M.decision (Event.measurable_interval d (τ b γ r))
    (Event.measurable_interval d (τ b γ t)) (Event.disjoint_interval hrt)
    ((hu.avg_orbit_norm t v).trans hv) (h r hr) (h t ht)⟩

include q

theorem event_records_iff :
    EventRecords b γ U M v T d e ↔
      ∀ y ∈ Icc (τ b γ (-(T/4))) (τ b γ (T/4)),
        1-e ≤ Event.success M d y (U (decode b γ T y) v) := by
  have hl : -T ≤ -(T/4) := by linarith [q.duration]
  have hh : T/4 ≤ T := by linarith [q.duration]
  have hm : -(T/4) ≤ T/4 := by linarith [q.duration]
  have hsub : Icc (-(T/4)) (T/4) ⊆ Icc (-T) T := Icc_subset_Icc hl hh
  constructor
  · intro h y hy
    obtain ⟨t,ht,rfl⟩ := onto q b hl hh hm hy
    rw [decode_exact q b (abs_le.mpr (hsub ht))]
    exact h t (abs_le.mpr ht)
  intro h t ht
  have hs := (strict q b).monotoneOn
  have hv := hsub (abs_le.mp ht)
  have h' := h (τ b γ t) ⟨hs (hsub (left_mem_Icc.mpr hm)) hv (abs_le.mp ht).1,
    hs hv (hsub (right_mem_Icc.mpr hm)) (abs_le.mp ht).2⟩
  rwa [decode_exact q b (abs_le.mpr hv)] at h'

theorem pairs_of_binary (h : BinaryRecords b γ U v T d e) :
    Event.Pairs U v T (coordinateRadius b γ T d) e :=
  fun _ _ hr ht hrt => h _ _ hr ht (separated q b hr ht hrt)

theorem pairs_of_events (hu : GroupLaw U) (hv : ‖v‖ = 1)
    (h : EventRecords b γ U M v T d e) :
    Event.Pairs U v T (coordinateRadius b γ T d) e :=
  pairs_of_binary q b (binary_of_events b hu hv h)

/-- This positive error floor is state dependent and needs no energy moment.
The candidate-specific tests are allowed even when no common POVM is given. -/
theorem binary_gap (hu : GroupLaw U) (hl : Lower U L) (hv : ‖v‖ = 1)
    (hd : 0 ≤ d) (hL : 2*d < spanTime b γ T) :
    ∃ m : ℝ, 0 < m ∧ ∀ e : ℝ, BinaryRecords b γ U v T d e → m ≤ e := by
  obtain ⟨hr,hT,_⟩ := radius_bounds q b hd hL
  obtain ⟨m,hm,hh⟩ := Harmonic.fixed_state hu hl hv hr hT
  exact ⟨m,hm,fun e h => hh e (pairs_of_binary q b h)⟩

theorem event_gap (hu : GroupLaw U) (hl : Lower U L) (hv : ‖v‖ = 1)
    (hd : 0 ≤ d) (hL : 2*d < spanTime b γ T) :
    ∃ m : ℝ, 0 < m ∧ ∀ (M : Event.Measurement ℝ E) (e : ℝ),
      EventRecords b γ U M v T d e → m ≤ e := by
  obtain ⟨m,hm,hh⟩ := binary_gap q b hu hl hv hd hL
  exact ⟨m,hm,fun _ e h => hh e (binary_of_events b hu hv h)⟩

#print axioms discrete_records
#print axioms event_records_iff
#print axioms pairs_of_events
#print axioms binary_gap
#print axioms event_gap
end ADM.Slice.Proper
