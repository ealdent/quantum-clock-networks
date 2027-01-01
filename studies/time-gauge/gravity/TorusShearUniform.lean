import TorusShearUniformCost
import TorusShearUniformPairCost
import TorusShearUniformTiming

/-! # One finite shear experiment on a continuum, with or without a persistent sign -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
open Readout (pointer)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {s c a T ε p h t d δ : ℝ} {u : Atlas s c} {j : Fin 5}
  {Γ : ℝ → ℝ → TorusAtlas.State} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {E : Fock.Lift.Scheme} {J : Reserve E} {R : ℕ} {w : Window u a}
  {K : Set Fock.Space} {M : ℕ → Marks}

namespace Counter
open Synthesis
open Regraph (Datum Mark Valid period)
variable {U : Datum} {b v : ℝ}

/-- For a prescribed compact set of launches, one schedule and one decoder
time every query in the common window. The unknown launch is shared by the
reference tags and the query tag within each statistical experiment. -/
theorem Band.timer (r : Band u a j b d T ε v Γ)
    (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ) (hm : Tendsto M atTop atTop)
    (g : Valid U) (m : Mark) (hK : IsCompact K) :
    ∃ S : ℝ → Settings, ∀ τ ∈ Ioc (0:ℝ) T, ∀ h ∈ Ioo (0:ℝ) (S τ).limit,
      ∀ x ∈ K, ‖x‖ = 1 →
      let D := sensor J R M w β ρ j g m (S τ).n (S τ).k (S τ).L h
      let X := fun p => pre J R a ρ j p h x
      Calibrated u a j Γ b d T (v*τ/64) D X ∧
      ∀ p, b ≤ |p| → |p| ≤ d → ∀ t, |t| ≤ T → ∀ e > (0:ℝ),
        Trials.risk (tagged T τ t (fun y => coherent (D y) j (X p)))
          (fun a : Trials.Record (Sample T τ) (timeShots T τ v e) =>
            τ ≤ |estimate T τ a - t|) ≤ e := by
  obtain ⟨S,hS⟩ := r.schedule w hb β ρ J R hm g m hK
  refine ⟨fun τ => S (v*τ/64),?_⟩
  intro τ hτ h hh x hx hx'
  have hv := mul_pos r.speed hτ.1
  have q := hS (v*τ/64) (by positivity) h hh.1 hh.2 _ hx hx'
  exact ⟨q,fun _ hl hp _ ht _ he => q.time_samples r hτ.1 le_rfl he hl hp ht⟩

def referenceFrame : ScaleTT.Frame := ⟨fun _ => 1,fun _ => zero_lt_one,1,zero_lt_one⟩

def referenceWidth : TorusQuantum.Width := ⟨1,zero_lt_one⟩

/-- A fully instantiated radial band, positive time interval and apparatus.
Both tests use the same gate and preparations. Only the grouping and number
of repetitions differ. The graph is flat, the mode fundamental, and the
carrier is the six-graviton encoding of the signal vacuum. -/
theorem fixed_experiment (s : ℝ) {c : ℝ} (hc : c ≠ 0) (j : Fin 5) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a), WaveBounds u a ∧
    ∃ (M : ℕ → Marks), Tendsto M atTop atTop ∧
    ∃ d T ε Γ v, 0 < d ∧ 0 < T ∧ Band u a j (d/2) d T ε v Γ ∧
    ∃ (S : Settings) (h : ℝ), h ∈ Ioo (0:ℝ) S.limit ∧
      let D := sensor Fock.six 0 M w referenceFrame referenceWidth j
        (ADM.Slice.GraphFlux.flat_space 0) fundamental S.n S.k S.L h
      let X := fun p => blank 0 a referenceWidth j p h
      let η := v*(T/2)
      Calibrated u a j Γ (d/2) d T (η/64) D X ∧
      ∀ p, d/2 ≤ |p| → |p| ≤ d → ∀ t, T/2 ≤ |t| → |t| ≤ T →
        let A := coherent (D t) j (X p)
        let B := coherent (D t) j (X (-p))
        let Q := mixture (D t) j (X p)
        Recoil (D t) j (X p) (rise u a j p*|t|) ∧
        (A+B)/2 = Q (1/2) ∧
        ∀ e > (0:ℝ), ∀ z ∈ Icc (0:ℝ) 1,
          Reliable η e A (Q z) (shots η e) ∧
          ∀ z' ∈ Icc (0:ℝ) 1, Reliable (η^2/8) e
            ((agree A A + agree B B)/2) (agree (Q z) (Q z')) (shots (η^2/8) e) := by
  obtain ⟨u,a,w,hb,M,hm,d,ε,Γ,hd,H⟩ := hidden_clock s hc j
  obtain ⟨T,v,hT,r,G⟩ := H (d/2) ⟨half_pos hd,half_lt_self hd⟩
  obtain ⟨S,hS⟩ := G referenceFrame referenceWidth 0 (ADM.Slice.GraphFlux.flat_space 0) fundamental
  let L := S (T/2)
  have hh : L.limit/2 ∈ Ioo (0:ℝ) L.limit := ⟨half_pos L.positive,half_lt_self L.positive⟩
  obtain ⟨q,hq⟩ := hS (T/2) ⟨half_pos hT,(half_lt_self hT).le⟩ _ hh
  refine ⟨u,a,w,hb,M,hm,d,T,ε,Γ,v,hd,hT,r,L,_,hh,q,?_⟩
  intro p hl hp t ht₀ ht
  obtain ⟨hr,hR⟩ := hq p hl hp t ht₀ ht
  dsimp only [blank]
  rw [← mirror_switch]
  refine ⟨hr,parity_marginal _ _ _,?_⟩
  intro e he z hz
  exact ⟨hR e he z hz,(q.pair_samples w r (half_pos hT) le_rfl he hl hp ht₀ ht).2 z hz⟩

#print axioms Band.timer
#print axioms fixed_experiment
#print axioms Uniform.Tracks
#print axioms Uniform.Stages
#print axioms dial
#print axioms Band
#print axioms Settings
#print axioms Calibrated
#print axioms coherent
#print axioms mixture
#print axioms binary
#print axioms detects
#print axioms acceptance
#print axioms Reliable
#print axioms phaseLaw
#print axioms splitLaw
#print axioms shots
#print axioms affinity
#print axioms scaleCost
#print axioms agree
#print axioms paired
#print axioms referenceFrame
#print axioms referenceWidth
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
