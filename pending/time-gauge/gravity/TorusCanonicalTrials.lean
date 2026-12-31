import TorusCanonicalTrialsTables
import TorusCanonicalEffects

/-! # Independent repetitions of the stationary nonlinear detector -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trials
open scoped Classical
variable {ι : Type*} {n : ℕ} {p : ι → ℝ} {ε : ℝ}
open Filter Set
open scoped Topology
open AntiWick.Infinite (neutral End)
open Pair.Sample (ev IsPOVM)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock.Lift (Reserve)
open Apparatus (RadiativePOVM target)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {l : ℕ}

/-- The ordered product law for a physical POVM on fresh copies of one
unit state. This includes its failure outcome if it has one. -/
theorem sample_law {G : Fin l → End} (hG : IsPOVM G) {y : ↥neutral} (hy : ‖y‖ = 1) :
    (∀ i, 0 ≤ ev y (G i)) ∧ ∑ i, ev y (G i) = 1 := by
  refine ⟨fun i => hG.positive i y,?_⟩
  rw [← map_sum,hG.total,Pair.Sample.ev_one,hy,one_pow]

theorem sample_decoder {G : Fin l → End} (hG : IsPOVM G) {y : ↥neutral}
    (hy : ‖y‖ = 1) (hn : 0 < n) (he : 0 < ε) {bad : Record (Fin l) n → Prop}
    (hs : ∀ a, (∀ i, |empirical a i - ev y (G i)| < ε) → ¬ bad a) :
    risk (fun i => ev y (G i)) bad ≤ 1 / ((n:ℝ) * ε^2) :=
  decoder (sample_law hG hy).1 (sample_law hG hy).2 hn he hs

variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
    {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E}
    {D : Layout J} (P : Apparatus ρ w D) {G : Fin l → Device} {K : Set Fock.Space}

/-- For a fixed tolerance δ for physical approximation, the same scale
threshold works for all sample counts, input unit states in the compact set,
matched frames and readings. The decoder may also depend on these parameters.
Its success criterion compares the record to the ideal radiative law. -/
theorem apparatus (hG : RadiativePOVM G) (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ t : Reading a, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
        ∀ bad : Record (Fin (l+1)) n → Prop,
          (∀ r, (∀ i, |empirical r i - target s c t G x i| < ε + δ) → ¬ bad r) →
          risk (P.prob h β t G x) bad ≤ 1 / ((n:ℝ) * ε^2) := by
  filter_upwards [P.outcome_limit G hK hδ] with h hh β hm x hx hunit t n hn ε he bad hs
  have hsum : ∑ i, P.prob h β t G x i = 1 := by rw [P.prob_sum h β t hG x,hunit,one_pow]
  exact decoder_near (P.prob_nonneg h β t hG x) hsum hn he
    (fun i => (hh β hm x hx t i).le) hs

#print axioms weight_sum
#print axioms total_variance
#print axioms precise
#print axioms decoder_near
#print axioms concentration
#print axioms capacity
#print axioms sample_law
#print axioms sample_decoder
#print axioms apparatus
end ADM.Quantum.Osgood.Quadratic.Canonical.Trials
