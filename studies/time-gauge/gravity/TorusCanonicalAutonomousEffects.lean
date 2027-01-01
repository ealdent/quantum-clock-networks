import TorusCanonicalAutonomousReadout
/-! # Observed two-port effects throughout the autonomous read window -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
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
set_option maxHeartbeats 2200000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


variable {radius τ : ℝ} (F : Plan P L d K radius τ)

def reading (ha : 0 < a) (h : ℝ) (β : ScaleTT.Frame) {φ : Type} [Fintype φ]
    (θ : φ → ℝ) (z : φ → ℂ) (ψ : View) (r t : Reading a) (l v : ℝ) (x : Fock.Space)
    (B : Set (Fin 2 × Fin 2)) : ℝ :=
  portsRead F.protocol h (ticks F.protocol h)
    (presented F.protocol (F.N h) F.q d F.y h β r t l v (ticks F.protocol h) ha θ z x ψ) B

theorem measured_shift (ha : 0 < a) (hτ : τ ≤ a/3) (hK : IsCompact K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
    ∀ x ∈ K, ‖x‖ = 1 → ∀ (φ : Type) [Fintype φ] (θ : φ → ℝ) (z : φ → ℂ), (∀ i, Phase a (θ i)) →
      ∑ i, ‖z i‖^2 = 1 →
    ∀ (w' : φ → ℂ), ∑ i, ‖w' i‖^2 = 1 → ∀ ψ χ : View,
      reading F ha h β θ z ψ F.r F.t F.l F.v x bright + 1/8 <
        reading F ha h β θ w' χ F.r F.t 0 F.v x bright := by
  have hs := guaranteed F.ready (hK.insert F.z) ha (by norm_num : 0 < (1:ℝ)/32)
    F.trial.start.ge (by rw [F.trial.start]; positivity) (F.short.le.trans hτ)
    (by rw [F.trial.start]; exact F.trial.later)
  filter_upwards [hs] with h hh β hm x hx hn φ _ θ z hθ hz w' hw ψ χ
  have hb := hh.2.2 β hm x (mem_insert_of_mem F.z hx) hn
  have hr := (hb F.l F.v (le_max_left ..) (le_max_right ..) φ θ z hθ hz _ (presented_shows F.protocol (F.N h) F.q d F.y h β F.r F.t F.l F.v (ticks F.protocol h) ha θ z x ψ)).ports bright
  have hv := (hb 0 F.v (by rw [abs_zero]; exact (abs_nonneg F.l).trans (le_max_left ..))
    (le_max_right ..) φ θ w' hθ hw _ (presented_shows F.protocol (F.N h) F.q d F.y h β F.r F.t 0 F.v (ticks F.protocol h) ha θ w' x χ)).ports bright
  have ht := F.trial.shift x hx hn
  unfold reading
  linarith only [(abs_lt.mp hr).2,(abs_lt.mp hv).1,ht.1,ht.2]

theorem measured_minor (ha : 0 < a) (hτ : τ ≤ a/10) (hK : IsCompact K)
    (hrt : (r.val,t.val) ∈ F.bins) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
    ∀ (φ : Type) [Fintype φ] (θ : φ → ℝ) (z : φ → ℂ), (∀ i, Phase a (θ i)) →
      ∑ i, ‖z i‖^2 = 1 →
    ∀ ψ : View, 1/512 < minor (fun i j => reading F ha h β θ z ψ r t F.v F.v F.z {(i,j)}) := by
  have hr : r.val ∈ Ioo F.r₀ F.r₁ := hrt.1
  have ht : t.val ∈ Ioo F.t₀ F.t₁ := hrt.2
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := F.order
  have hbr := F.short
  have hs := guaranteed F.ready (hK.insert F.z) ha (by norm_num : 0 < (1:ℝ)/64)
    (by linarith [hr.1] : 0 ≤ r.val) (by linarith [hr.2])
    (by linarith [ht.2] : t.val ≤ a/3) (by linarith [hr.2,ht.1])
  filter_upwards [hs] with h hh β hm φ _ θ z hθ hz ψ
  have hb := hh.2.2 β hm F.z (mem_insert ..) F.trial.norm F.v F.v
    (le_max_right ..) (le_max_right ..) φ θ z hθ hz _
    (presented_shows F.protocol (F.N h) F.q d F.y h β r t F.v F.v (ticks F.protocol h) ha θ z F.z ψ)
  apply (F.open_test r t hr ht).bounds.robust
  intro i j
  have hi := hb.ports {(i,j)}
  rw [Successive.singleton] at hi
  exact hi.le.trans (by norm_num)

#print axioms measured_shift
#print axioms measured_minor

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
