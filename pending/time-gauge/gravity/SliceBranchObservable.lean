import SliceMultiTransportMark
import SliceBranchTransport
import SliceBranchPinchLimit

/-! # Observable selection and invariance on the marked component -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Branch
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState)
variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ η δ D t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
open Sample.Binary (weights site)
variable {h : ℝ} {n : ℕ} (b : Gauge u) (ρ : TorusQuantum.Width)
open Dressed
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.TorusUnitary (Path)
open Multi (vacuum chart)
attribute [local instance] Quantum.TorusUnitary.Path.realE
variable (β : ScaleTT.Frame) (w : Window u a) (S : Finset X) (x : X)
open Quantum.Osgood (clockU atPlanck)
open Multi.Transport (rotate)
abbrev action (h : ℝ) (L : End) :=
  Multi.Transport.lift (vacuum q₁ q₂ b) false h (path β ρ w h) (event x) S L

def compatible (h : ℝ) (L : End) : Prop :=
  ∀ {S : Finset X} {N : X → ℝ} {B : X → X}
    (hn : Regular S ℝ N) (hb : Regular S X B),
  Commute (action q₁ q₂ b ρ β w S x h L)
    (Multi.Transport.gen (vacuum q₁ q₂ b) false (weights (Sharp.projection a ρ j p₁ p₂ h))
      h (path β ρ w h) (event x) hn hb)

theorem of_commute {L : End} (hl : Commute L (Sharp.projection a ρ j p₁ p₂ h)) :
    compatible q₁ q₂ b ρ β w x h L := by
  intro R N B hn hb
  apply Multi.Transport.commutes
  rintro (_|_)
  · exact hl
  exact (Commute.one_right _).sub_right hl

theorem compatible_iff (hd : Distinct.Separated q₁ q₂) (hh : 0 < h) (L : End) :
    compatible q₁ q₂ b ρ β w x h L ↔ Commute L (Sharp.projection a ρ j p₁ p₂ h) := by
  refine ⟨fun he => ?_,of_commute q₁ q₂ b ρ β w x⟩
  have ht : 0 < min T₁ T₂ := lt_min q₁.duration q₂.duration
  have hz := Multi.horizontal_mem q₁ q₂ b (abs_of_pos ht).le 0
  apply (Multi.Transport.tested_iff _ false _ _ _ (path β ρ w h) (event x)
    hz (Multi.metric_ne q₁ q₂ b hd 0 ht le_rfl) hh.ne').mp
  exact ⟨he _ _,fun _ => he _ _⟩

theorem maps (hh : 0 < h) (L : End) {Ψ : ↥(sections q₁ q₂ b ρ β w S x h)}
    (hs : valid q₁ q₂ b ρ β w S x Ψ) :
    valid q₁ q₂ b ρ β w S x (action q₁ q₂ b ρ β w S x h L Ψ) :=
  Multi.Transport.all_lifts _ _ _ L _ _ _
    (Sharp.is_projection a ρ j p₁ p₂ h).isIdempotentElem hh.ne' @hs

def observed (h : ℝ) (L : End) (Ψ : ↥(sections q₁ q₂ b ρ β w S x h)) (R : Surface) : ℝ :=
  (⟪Ψ.val R,(action q₁ q₂ b ρ β w S x h L Ψ).val R⟫_ℂ).re

theorem observed_eq (hh : 0 < h) (L : End) {Ψ : ↥(sections q₁ q₂ b ρ β w S x h)}
    (hs : valid q₁ q₂ b ρ β w S x Ψ) {R : Surface}
    (hc : Connected (chart (vacuum q₁ q₂ b) false) S (horizontal 0) R) :
    observed q₁ q₂ b ρ β w S x h L Ψ R = Sample.ev (Ψ.val (horizontal 0)) L :=
  congrArg Complex.re (Multi.Transport.expectation (vacuum q₁ q₂ b) false
    (weights (Sharp.projection a ρ j p₁ p₂ h)) h (path β ρ w h) (event x) L hh.ne'
    (Multi.Transport.binary (Sharp.is_projection _ _ _ _ _ _).isIdempotentElem)
    (Multi.Transport.complete _) @hs (R₀:=horizontal 0) rfl hc)
#print axioms of_commute
#print axioms compatible_iff
#print axioms maps
#print axioms observed_eq

end Branch

end ADM.Slice
