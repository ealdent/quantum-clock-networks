import TorusCanonicalAutonomousTape
/-! # Partial clock histories are computed by local tape transitions -/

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


def ink (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r : Reading a)
    (j : ℕ) (g : ℕ → Reading a) : System →ₗᵢ[ℂ] Bank (Logs R h j) :=
  column (monitor_complete R h β r j g)

theorem ink_at (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r : Reading a)
    (j : ℕ) (g : ℕ → Reading a) (u : System) (i : Logs R h j) :
    ink R h β r j g u i = monitor R h β r j g i u := rfl

theorem ink_initial (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r : Reading a)
    (g : ℕ → Reading a) (u : System) : ink R h β r 0 g u () = u := rfl

private theorem sample_ink (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame)
    (r : Reading a) (j : ℕ) (g : ℕ → Reading a) (u : System) (i : Logs R h (j+1)) :
    sample R h β r j g (fun i => monitor R h β r j g i u) i =
      monitor R h β r (j+1) g i u := by
  induction j generalizing g u with
  | zero =>
    obtain ⟨i,_|z⟩ := i
    · simp only [sample,monitor,ContinuousLinearMap.one_apply]; split <;> rfl
    cases z
    simp only [sample,monitor,ContinuousLinearMap.one_apply]
    split <;> rfl
  | succ j ih =>
    obtain ⟨i,_|z⟩ := i
    · rfl
    simp only [sample,monitor]
    by_cases ht : r.val ≤ L.display i
    · simp only [if_pos ht,ContinuousLinearMap.zero_apply]
      exact congrArg (fun v => v z) (map_zero (advance R h β r j (tail g)))
    simp only [if_neg ht,ContinuousLinearMap.mul_apply]
    exact ih (tail g) ((Successive.move ρ w h β (g 0) (g 1)) (tape R h i u)) z

theorem advance_ink (R : Protocol P L Y) (h : ℝ) (β : ScaleTT.Frame) (r : Reading a)
    (j : ℕ) (g : ℕ → Reading a) (u : System) :
    advance R h β r j g (ink R h β r j g u) = ink R h β r (j+1) g u :=
  PiLp.ext (sample_ink R h β r j g u)

#print axioms ink_at
#print axioms ink_initial
#print axioms advance_ink

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
