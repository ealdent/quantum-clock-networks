import SliceBranchHistoryWords
import SliceBranchSymbolTrack

/-! # Words in the 27 calibrated spatial metric, inverse and curvature entries -/

noncomputable section
namespace ADM.Slice.Branch.History
open Filter Set
open scoped Topology InnerProductSpace
open Quantum Quantum.Motion
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (Detector UniformZero packetState clockU atPlanck)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1450000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ D : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

open Quantum.TorusAtlas (Gauge)
open Geometry (Kind Calibrated)
open ADM (I)
abbrev Component := Kind × I × I

/-- Each query has an independent time and spatial point. -/
structure Entry where
  key : Component
  time : ℝ
  point : X

variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
  (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)

def sensor (k : Component) : Detector :=
  (k.1.reading u 0 k.2.1 k.2.2).detector w ρ (Geometry.common q₁ q₂ ρ)

def ask (e : Entry) : Query := (sensor q₁ q₂ w ρ e.key, e.time)

def record (f : Frame) (b : Gauge u) (γ : ℝ → TorusAtlas.State) (L : List Entry) : ℝ :=
  (L.map fun e => e.key.1.sample f b γ e.time e.point e.key.2.1 e.key.2.2).prod

theorem sensors :
    (Set.range (sensor q₁ q₂ w ρ)).Finite ∧
    ∀ B ∈ Set.range (sensor q₁ q₂ w ρ), Continuous B.value := by
  refine ⟨Set.finite_range _,?_⟩
  rintro _ ⟨k,rfl⟩
  exact (k.1.reading u 0 k.2.1 k.2.2).continuous w ρ (Geometry.common q₁ q₂ ρ)

theorem admitted {L : List Entry} (hL : ∀ e ∈ L, |e.time| ≤ D) :
    Admissible (Set.range (sensor q₁ q₂ w ρ)) D (L.map (ask q₁ q₂ w ρ)) := by
  intro q hq
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  exact ⟨⟨e.key,rfl⟩,hL e he⟩

theorem record_pair (H : Calibrated q₁ q₂ D)
    {L : List Entry} (hL : ∀ e ∈ L, |e.time| ≤ D) (b₁ b₂ : Gauge u) :
    classical β ρ γ₁ (L.map (ask q₁ q₂ w ρ)) =
      record (Multi.vacuum q₁ q₂ b₁ false) b₁ γ₁ L ∧
    classical β ρ γ₂ (L.map (ask q₁ q₂ w ρ)) =
      record (Multi.vacuum q₁ q₂ b₂ true) b₂ γ₂ L := by
  constructor
  · rw [classical,record,List.map_map]
    apply congrArg List.prod
    refine List.map_congr_left fun e he => ?_
    have ht := hL e he
    exact e.key.1.realize
      (Geometry.calibrated_at q₁ q₂ w b₁ β ρ (ht.trans H.inside) (H.flags _ ht)).1
      e.point e.key.2.1 e.key.2.2
  · rw [classical,record,List.map_map]
    apply congrArg List.prod
    refine List.map_congr_left fun e he => ?_
    have ht := hL e he
    exact e.key.1.realize
      (Geometry.calibrated_at q₁ q₂ w b₂ β ρ (ht.trans H.inside) (H.flags _ ht)).2
      e.point e.key.2.1 e.key.2.2

#print axioms record_pair
end ADM.Slice.Branch.History
