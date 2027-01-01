import SliceHorizontal

/-! # Recover the actual physical packet on an Einstein segment -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open Set Filter Dressed
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Motion.Moving (Segment)
open Quantum.TorusUnitary (Path)
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.AntiWick.Infinite (neutral)
open Quantum.Osgood (packetState)
open Einstein (segmentFrame segment_jet)
attribute [local instance] Quantum.TorusUnitary.Path.realE

variable {s c a ε T h r t : ℝ} {u : Atlas s c} {b : Gauge u}
  {γ : ℝ → Quantum.TorusAtlas.State} {S : Finset X} {x : X}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Path E}

/-- On a horizontal slice the coordinate T is the Einstein coordinate time.
On all other surfaces the clock is the chosen event label. -/
theorem Dressed.Solves.propagates {q : Segment u a T ε γ}
    {Ψ : ↥(space A h (event x) (segmentFrame b q) S)}
    (hs : Solves Ψ) (hh : h ≠ 0) (hr : |r| ≤ T) (ht : |t| ≤ T) :
    Ψ.val (horizontal t) = A.U h⁻¹ r t (Ψ.val (horizontal r)) :=
  hs.transport hh (Einstein.horizontal_connected b q hr ht S)

theorem Dressed.Solves.equation {q : Segment u a T ε γ}
    {Ψ : ↥(space A h (event x) (segmentFrame b q) S)}
    (hs : Solves Ψ) (hh : h ≠ 0) (ht : |t| ≤ T) :
    HasDerivAt (fun r => Ψ.val (horizontal r))
      (A.generator h⁻¹ t (Ψ.val (horizontal t))) t := by
  have he : HasDerivAt (fun s => event x (horizontal s)) 1 t := hasDerivAt_id' _
  simpa only [one_smul] using hs.derivative hh (Einstein.horizontal_plot S t)
    (Einstein.horizontal_good b q ht S) he

variable (β : Quantum.ScaleTT.Frame) (ρ : Quantum.TorusQuantum.Width) (w : Window u a)

/-- Every neutral input extends to a joint solution. Conversely, every
solution with that input gives the same actual quantum packet, throughout
the Einstein window, at every positive Planck scale. -/
theorem Einstein.recover (b : Gauge u) (q : Segment u a T ε γ)
    (S : Finset X) (x : X) (hh : 0 < h) (ψ : ℝ → ↥neutral) :
    let R := space (path β ρ w h) h (event x) (segmentFrame b q) S
    (∃ Ψ : ↥R, Solves Ψ ∧ Ψ.val (horizontal 0) = ψ h) ∧
    (∀ Ψ : ↥R, Solves Ψ → Ψ.val (horizontal 0) = ψ h →
      ∀ t, |t| ≤ T → Ψ.val (horizontal t) = packetState β ρ w ψ h t) := by
  dsimp only
  refine ⟨onto _ _ _ _ _ _ _,?_⟩
  intro Ψ hs he t ht
  rw [hs.propagates hh.ne' q.zero ht,he,U_eq_packet β ρ w hh ψ t]
#print axioms Dressed.Solves.propagates
#print axioms Dressed.Solves.equation
#print axioms Einstein.recover

end ADM.Slice
