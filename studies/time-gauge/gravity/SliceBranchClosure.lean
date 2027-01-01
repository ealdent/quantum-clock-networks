import SliceMultiVacuum
import SliceBranchRealize
import SliceBranchEscape
import SliceBranchVoteDistance

/-! # The ideal branch projection and the finite sign vote have different constraint algebras -/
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
def Closes (F : Bool → Frame) (P : End) (h : ℝ) : Prop :=
  ∀ {S : Finset X} {N M : X → ℝ} {B C : X → X}
    (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C),
  let J := Multi.gen F false (weights P) h hn hb
  let K := Multi.gen F false (weights P) h hm hc
  J*K-K*J = Multi.raised F false (weights P) h hn hb hm hc

theorem closes_iff {P : End} (hs : Distinct.Separated q₁ q₂) (hh : h ≠ 0) :
    Closes (Multi.vacuum q₁ q₂ b) P h ↔ P * P = P := by
  constructor
  · intro hc
    exact (Multi.vacuum_iff q₁ q₂ b false P hs hh).mp (fun i =>
      hc (regular_one site) (regular_zero site) (regular_pulse site (i,false)) (regular_zero site))
  · intro hp S N M B C hn hb hm hc
    exact Multi.projective _ _ _ _ hn hb hm hc hp

theorem ideal (F : Bool → Frame) (a : ℝ) (j : Fin 5) (p₁ p₂ h : ℝ) :
    Closes F (Sharp.projection a ρ j p₁ p₂ h) h := by
  intro S N M B C hn hb hm hc
  exact Multi.projective _ _ _ _ hn hb hm hc (Sharp.is_projection _ _ _ _ _ _).isIdempotentElem

/-- This part needs no assumption on the far tails of a calibration. -/
theorem vote_iff (hs : Distinct.Separated q₁ q₂) (hh : h ≠ 0)
    {K : End} (hk : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hn : 0 < n) :
    Closes (Multi.vacuum q₁ q₂ b) (Vote.effect K n) h ↔ K^2 = 1 := by
  rw [closes_iff q₁ q₂ b hs hh,← sq]
  exact Vote.idempotent_iff hk hc hn
#print axioms closes_iff
#print axioms ideal
#print axioms vote_iff

end Branch

end ADM.Slice
