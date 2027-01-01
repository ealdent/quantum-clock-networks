import TorusDefectDuhamel

/-! # Clipping commutes with translations on the omitted sites separately -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite (embed)
variable (S : Finset Site) (j : I) (θ : ℝ)
def step (i : Site) := if i ∈ S then 0 else θ

theorem local_turn (i : Site) (z : Labels) :
    turn (omitted S j) θ z ∘ embed {i} =
    turn (AntiWick.Infinite.component j) (step S θ i) z ∘ embed {i} := by
  funext m
  rcases m with g|⟨l,d⟩
  · simp [turn,Bargmann.phase,omitted,AntiWick.Infinite.component]
  have he : l.val = i := Finset.mem_singleton.mp l.property
  by_cases hi : i ∈ S <;>
    simp [turn,Bargmann.phase,omitted,he,step,hi]

theorem partial_action (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ha : 0 < a) (r : ℝ) (i : Site) (z : Labels) :
    project {i} (data b ρ ha b.unit r (turn (omitted S j) θ z)) =
      TorusQuantum.action (step S θ i • axis j) (project {i} (data b ρ ha b.unit r z)) := by
  rw [← turned b ρ ha {i} r j (step S θ i) z,projection,projection,local_turn]

theorem shear_fixed (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : 0 < a) (r : ℝ) (z : Labels) :
    let x := data b ρ ha b.unit r z
    let y := data b ρ ha b.unit r (turn (omitted S j) θ z)
    y.2.1.1 = x.2.1.1 ∧ y.2.2.1 = x.2.2.1 := by
  constructor <;> funext i <;>
    simp [data,bound_hom,rawQ,rawP,turn,Bargmann.phase,omitted]

#print axioms local_turn
#print axioms partial_action
#print axioms shear_fixed

end ADM.Quantum.TorusAtlas.Clip.Defect
