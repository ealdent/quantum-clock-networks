import TorusParitySpan

/-! # Both spectator operators and even symbols lie in the competing subspace -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open MeasureTheory AntiWick.Infinite
open AntiWick (turn character)
open scoped ENNReal

theorem physical_even {f : Labels → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (hi : ∀ m, Invariant (AntiWick.Infinite.component m) f)
    (he : ∀ y, f (flip k y) = f y) :
    Respects k (physical f hf hb hi) := by
  intro x
  change ⟪(parity k x).val,AntiWick.Infinite.operator f hf hb (parity k x).val⟫_ℂ =
    ⟪x.val,AntiWick.Infinite.operator f hf hb x.val⟫_ℂ
  rw [transport,AntiWick.Infinite.diagonal,AntiWick.Infinite.diagonal]
  simp only [Function.comp_apply,he]

def Omits (k : Site) (f : Labels → ℝ) : Prop :=
  ∀ x y : Labels, (∀ m : AllMode, m ≠ .inr (k,true) → m ≠ .inr (k,false) → x m = y m) →
    f x = f y

theorem omitted (k : Site) {f : Labels → ℝ} (h : Omits k f) (x : Labels) : f (flip k x) = f x := by
  apply h
  intro m h1 h2
  rcases m with g|⟨l,e⟩
  · simp [flip,turn,Bargmann.phase,mark]
  have hn : l ≠ k := by
    intro hl
    subst l
    cases e <;> contradiction
  simp [flip,turn,flip_phase,hn]

theorem spectator {f : Labels → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (hi : ∀ m, Invariant (AntiWick.Infinite.component m) f)
    (hs : Omits i f ∨ Omits j f ∨ Omits k f) :
    physical f hf hb hi ∈ Alternatives i j k := by
  apply inclusion
  rcases hs with h|h|h
  · exact Or.inl (physical_even hf hb hi (omitted _ h))
  · exact Or.inr (Or.inl (physical_even hf hb hi (omitted _ h)))
  · exact Or.inr (Or.inr (physical_even hf hb hi (omitted _ h)))

#print axioms physical_even
#print axioms omitted
#print axioms spectator

end ADM.Quantum.TorusAtlas.Clip.WaveParity
