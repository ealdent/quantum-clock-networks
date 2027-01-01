import TorusCanonicalAutonomousMessages
import TorusCanonicalAutonomousGuarantee
/-! # Unknown phase reconstructed from one printed first-stop index -/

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


variable {ha : 0 < a} {j : Address k} {ψ : View}
open scoped Classical

def readFirst (R : Protocol P L Y) (h : ℝ) (k : ℕ)
    (ξ : Deck (Preset k) (Console R h k)) (S : Set ℕ) :=
  ∑ o : Reports R h k, image R h k ξ (some o) * (if mark o.1.1 ∈ S then 1 else 0)

def sender (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ) (ha : 0 < a)
    (x : Fock.Space) (ψ : View) (j : Address k) :=
  presented R n q d y h β r t l v k ha (preset a k) (codeword k j) x ψ

theorem report_one (o : Reports R h k) :
    reportLaw R n q d y h β r t l v k ha (preset a k) (codeword k j) x o =
      Trigger.weight R n q d y h β r t l v k (line ha (distinguish a k j) k) (following ha (distinguish a k j) k) x o := by
  unfold reportLaw
  rw [Finset.sum_eq_single (spaced k j)]
  · simp [codeword,distinguish]
  · exact fun i _ h => by simp [codeword,h]
  simp

theorem readFirst_gap (hx : ‖x‖ = 1) (S : Set ℕ) :
    |readFirst R h k (sender R n q d y h β r t l v k ha x ψ j) S -
      Trigger.logged R n q d y h β r t l v k (line ha (distinguish a k j) k) (following ha (distinguish a k j) k) x S| ≤ ceiling k := by
  have hh := presented_shows R n q d y h β r t l v k ha (preset a k) (codeword k j) x ψ
  refine le_trans ?_ ((hh.erasure (codeword_mass k j) hx).1.2)
  rw [← hh.exact_loss (codeword_mass k j) hx]
  rw [readFirst,Trigger.logged,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  rw [report_one]
  split
  · simp only [mul_one]; exact le_rfl
  simp

theorem readFirst_high (hx : ‖x‖ = 1) (hk : 2 ≤ k)
    (H : Accurate R n q d y h β r t l v k (line ha (distinguish a k j) k) (following ha (distinguish a k j) k) x ε) :
    1 - (ceiling k + 3*ε) <
      readFirst R h k (sender R n q d y h β r t l v k ha x ψ j) (indices r k (distinguish a k j)) := by
  let S := indices r k (distinguish a k j)
  have h₀ := H.first (preset_phase ha (by omega : 0 < k) (spaced k j)) hk hx
    (S:=S) (z:=1) (.inl rfl) (fun _ hi => if_pos hi)
  have h₁ := H.logged S
  have h₂ := readFirst_gap (ha:=ha) (r:=r) (t:=t) (k:=k) (j:=j) (ψ:=ψ) (R:=R)
    (n:=n) (q:=q) (d:=d) (y:=y) (β:=β) (h:=h) (l:=l) (v:=v) hx S
  linarith only [(abs_lt.mp h₀).1,(abs_lt.mp h₁).1,(abs_le.mp h₂).1]

#print axioms report_one
#print axioms readFirst_gap
#print axioms readFirst_high

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
