import SliceBranchQuery
import SliceBranchCoherentClock
import SliceMultiTransportLocal

/-! # All pointwise extensions give the same selection rule -/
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
open Coherent (Contrast plus minus select align)
def extendsAt (h : ℝ) (L : End) : Prop :=
  Multi.Transport.Local (vacuum q₁ q₂ b) false (Sharp.projection a ρ j p₁ p₂ h)
    L h (path β ρ w h) (event x)

theorem extension (hd : Distinct.Separated q₁ q₂) (hh : 0 < h) (L : End) :
    extendsAt q₁ q₂ b ρ β w x h L ↔ Commute L (Sharp.projection a ρ j p₁ p₂ h) := by
  constructor
  · intro he
    have ht : event x (horizontal 0) = 0 := rfl
    exact (Multi.extension_iff hd hh.ne' (Sharp.is_projection a ρ j p₁ p₂ h).isIdempotentElem
      (b:=b) (i₀:=false)).mp (Multi.Transport.undress _ _ _ _ _ _ _ ht he)
  intro hl
  exact Multi.Transport.Local.of_commute _ _ _ _ _ _ _ rfl hl

theorem equivalence (hd : Distinct.Separated q₁ q₂) (hh : 0 < h) (L : End) :
    extendsAt q₁ q₂ b ρ β w x h L ↔ compatible q₁ q₂ b ρ β w x h L := by
  rw [extension q₁ q₂ b ρ β w x hd hh L,compatible_iff q₁ q₂ b ρ β w x hd hh L]

theorem blind (hd : Distinct.Separated q₁ q₂) (hh : 0 < h) {r l : ↥neutral}
    (hc : Contrast (Sharp.projection a ρ j p₁ p₂ h) r l δ) :
    ¬ extendsAt q₁ q₂ b ρ β w x h (select r) ∧
    ∀ (ι : Type) [Fintype ι] (D : Resolve.Detector ι ↥neutral),
      (∀ i, extendsAt q₁ q₂ b ρ β w x h (D.effect i)) →
        ∑ i, |born (D.effect i) r - born (D.effect i) l| ≤ 8*δ := by
  have hk := extension q₁ q₂ b ρ β w x hd hh
  exact ⟨fun he => hc.obstruction ((hk _).mp he),
    fun _ _ D hm => hc.povm D (fun i => (hk _).mp (hm i))⟩
#print axioms extension
#print axioms equivalence
#print axioms blind

end Branch

end ADM.Slice
