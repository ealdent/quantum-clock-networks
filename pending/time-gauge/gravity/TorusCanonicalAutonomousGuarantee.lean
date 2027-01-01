import TorusCanonicalAutonomousComparison
/-! # Uniform calibration through a common Hamiltonian -/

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
set_option maxHeartbeats 850000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


variable {φ : Type} [Fintype φ] {θ : φ → ℝ} {z : φ → ℂ} {ha : 0 < a}
    {ξ : Deck φ (Console R h k)}

open scoped Classical

theorem ports_gap (hz : ∑ i, ‖z i‖^2 = 1) (B : Set (Fin 2 × Fin 2)) :
    |portsRead R h k ξ B - flags q d y s c r t l v x B| ≤
      ∑ o, |image R h k ξ (some o) - blueprint R q d y h r t l v k ha θ z x o| := by
  rw [portsRead,←blueprint_marginal R q d y h r t l v k ha θ z x hz B,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  split
  · exact le_rfl
  · rw [sub_zero,abs_zero]; exact abs_nonneg _

structure Calibrated (R : Protocol P L Y) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (r t : Reading a) (l v : ℝ) (k : ℕ) (ha : 0 < a)
    (θ : φ → ℝ) (z : φ → ℂ) (x : Fock.Space) (ξ : Deck φ (Console R h k))
    (ε : ℝ) : Prop where
  norm : ‖ξ‖ = 1
  legal : ∀ o : Reports R h k, 0 < image R h k ξ (some o) →
    obeys R h r o.1.1 ∧ obeys R h t o.2.1
  timing : clockFailure R h r t k ξ < ε
  law : image R h k ξ none + ∑ o, |image R h k ξ (some o) -
    blueprint R q d y h r t l v k ha θ z x o| < ε
  ports : ∀ B : Set (Fin 2 × Fin 2),
    |portsRead R h k ξ B - flags q d y s c r t l v x B| < ε

theorem Shows.calibrated (H : Shows R n q d y h β r t l v k ha θ z x ξ)
    (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1)
    (hθ : ∀ i, Phase a (θ i)) (hk : 2 ≤ k) (he : 0 < ε) (hb : ceiling k < ε/5)
    (F : ∀ i, Accurate R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x (ε/5)) :
    Calibrated R q d y h r t l v k ha θ z x ξ ε := by
  have hm := H.total_error hz hx F
  refine ⟨H.unit hz hx,H.no_spurious,(H.timing hz hx hθ hk F).trans_lt (by linarith),
    hm.trans_lt (by linarith),fun B => ?_⟩
  refine (ports_gap (ha:=ha) (θ:=θ) hz B).trans_lt ?_
  linarith [(H.erasure hz hx).1.1]

/-- Uniform on all the quiet histories and on all powered readouts
throughout the common time band. No conditional probabilities occur. -/
theorem guaranteed (H : Ready R N q d y C K) (hK : IsCompact K) (ha : 0 < a)
    (he : 0 < ε) (h₀ : 0 ≤ r.val) (hr : r.val ≤ a/10)
    (ht : t.val ≤ a/3) (hd : r.val < t.val) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 2 ≤ ticks R h ∧ 4 * spacing a (ticks R h) < ε ∧
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ‖x‖ = 1 →
      ∀ l v : ℝ, |l| ≤ C → |v| ≤ C →
      ∀ (φ : Type) [Fintype φ] (θ : φ → ℝ) (z : φ → ℂ), (∀ i, Phase a (θ i)) →
      ∑ i, ‖z i‖^2 = 1 → ∀ ξ, Shows R (N h) q d y h β r t l v (ticks R h) ha θ z x ξ →
      Calibrated R q d y h r t l v (ticks R h) ha θ z x ξ ε := by
  filter_upwards [on_mesh H hK ha (by positivity : 0 < ε/5) h₀ hr ht hd,
      (ceiling_small R).eventually (gt_mem_nhds (by positivity : 0 < ε/5)),
      (spacing_small R).eventually (gt_mem_nhds (by positivity : 0 < ε/4))]
    with h hh hb hδ
  refine ⟨hh.1,by linarith,?_⟩
  intro β hm x hx hn l v hl hv φ _ θ z hθ hz ξ hξ
  exact hξ.calibrated hz hn hθ hh.1 he hb
    fun i => (hh.2 _ (hθ i)).2 β hm x hx hn l v hl hv

#print axioms ports_gap
#print axioms Shows.calibrated
#print axioms guaranteed

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
