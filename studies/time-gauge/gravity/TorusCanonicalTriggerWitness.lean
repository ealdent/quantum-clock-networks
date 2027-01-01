import TorusCanonicalTriggerGuardIndex
/-! # Measured backreaction and nonproduct statistics at display crossings -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g f : ℕ → Reading a}

variable {radius τ : ℝ}
variable (F : Plan P L d K radius τ)

/-- Joint probability with the onset of monitoring at the unknown
phase θ and either the intervention or its zero-strength control. -/
def portEvent (ha : 0 < a) (h : ℝ) (β : ScaleTT.Frame) (θ : ℝ)
    (r t : Reading a) (l v : ℝ) (x : Fock.Space) (B : Set (Fin 2 × Fin 2)) : ℝ :=
  let k := ticks F.protocol h
  outputs F.protocol (F.N h) F.q d F.y h β r t l v k
    (line ha θ k) (following ha θ k) x B

/-- Observing versus omitting the first gravitational probe changes the
second port probability. The clock tapes run in *both* experiments.
Even the two starting phases need not agree. -/
theorem disturbance (ha : 0 < a) (hτ : τ ≤ a/3) (hK : IsCompact K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
    ∀ x ∈ K, ‖x‖ = 1 → ∀ θ φ : ℝ, Phase a θ → Phase a φ →
      portEvent F ha h β θ F.r F.t F.l F.v x bright + 1/8 <
        portEvent F ha h β φ F.r F.t 0 F.v x bright := by
  have hs := on_mesh F.ready (hK.insert F.z) ha (by norm_num : 0 < (1:ℝ)/64)
    F.trial.start.ge (by rw [F.trial.start]; positivity) (F.short.le.trans hτ)
    (by rw [F.trial.start]; exact F.trial.later)
  filter_upwards [hs] with h hh β hm x hx hn θ φ hθ hφ
  have hr := (hh.2 θ hθ).2 β hm x (mem_insert_of_mem F.z hx) hn F.l F.v
    (le_max_left ..) (le_max_right ..)
  have hv := (hh.2 φ hφ).2 β hm x (mem_insert_of_mem F.z hx) hn 0 F.v
    (by rw [abs_zero]; exact (abs_nonneg F.l).trans (le_max_left ..)) (le_max_right ..)
  have ht := F.trial.shift x hx hn
  unfold portEvent
  linarith only [(abs_lt.mp (hr.outputs bright)).2,(abs_lt.mp (hv.outputs bright)).1,ht.1,ht.2]

/-- Any fixed thresholds in the plan's two open windows give an observed
port law separated from every product law, uniformly in the start phase. -/
theorem dependence (ha : 0 < a) (hτ : τ ≤ a/10) (hK : IsCompact K)
    (hrt : (r.val,t.val) ∈ F.bins) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
    ∀ θ : ℝ, Phase a θ →
      1/512 < minor (fun i j => portEvent F ha h β θ r t F.v F.v F.z {(i,j)}) := by
  have hr : r.val ∈ Ioo F.r₀ F.r₁ := hrt.1
  have ht : t.val ∈ Ioo F.t₀ F.t₁ := hrt.2
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := F.order
  have hbr := F.short
  have hs := on_mesh F.ready (hK.insert F.z) ha (by norm_num : 0 < (1:ℝ)/192)
    (by linarith [hr.1] : 0 ≤ r.val) (by linarith [hr.2])
    (by linarith [ht.2] : t.val ≤ a/3) (by linarith [hr.2,ht.1])
  filter_upwards [hs] with h hh β hm θ hθ
  have hb := (hh.2 θ hθ).2 β hm F.z (mem_insert ..) F.trial.norm F.v F.v
    (le_max_right ..) (le_max_right ..)
  apply (F.open_test r t hr ht).bounds.robust
  intro i j
  have hi := hb.outputs {(i,j)}
  rw [Successive.singleton] at hi
  exact hi.le.trans (by norm_num)

#print axioms disturbance
#print axioms dependence

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
