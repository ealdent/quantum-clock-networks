import TorusCanonicalAutonomousIndex
import TorusCanonicalAutonomousHardware
/-! # One record register measurement for all completion times -/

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


open scoped Classical
variable (R : Protocol P L Y) (h : ℝ) (k : ℕ)

abbrev chip := vertex (cells R h k) (layer k) (bits k)
abbrev Console := Book (chip R h k)

/-- Read the persistent data only. In particular, no individual program bit
or Hamming weight is resolved by this coarse projective measurement. -/
def tag : ∀ j, cells R h k j → Ticket R h k
  | .inl _,_ => none
  | .inr _,o => some o

def display (S : Face (bits k)) : chip R h k S → Ticket R h k :=
  tag R h k (layer k S.card)

variable (V : Pathway (cells R h k)) (x : System) (b' : Face (bits k) → ℂ)

private theorem tag_some (j : Step k) (c : ℂ) (o : Reports R h k) :
    (∑ u, @ite ℝ (tag R h k j u = some o) (Classical.propDecidable _) (‖c • V j x u‖^2) 0) =
      if j = .inr () then ‖c‖^2 * ‖V (.inr ()) x o‖^2 else 0 := by
  rcases j with j|⟨⟩
  · simp [tag]
  rw [if_pos rfl,Finset.sum_eq_single (show cells R h k (.inr ()) from o)]
  · rw [if_pos (show tag R h k (.inr ()) o = some o from rfl),norm_smul,mul_pow]
  · exact fun u _ hu => if_neg fun e => hu (Option.some.inj e)
  simp

private theorem tag_none (j : Step k) (c : ℂ) :
    (∑ u, @ite ℝ (tag R h k j u = none) (Classical.propDecidable _) (‖c • V j x u‖^2) 0) =
      if j = .inr () then 0 else ‖c‖^2 * ‖x‖^2 := by
  rcases j with j|⟨⟩
  · simp only [tag,if_true,norm_smul,mul_pow,←Finset.mul_sum,← PiLp.norm_sq_eq_of_L2,
      LinearIsometry.norm_map,reduceCtorEq,if_false]
  simp [tag]

theorem display_some (o : Reports R h k) :
    let ξ := spread (stages V (layer k) (bits k)) x b'
    (⟪ξ,mask (display R h k) (some o) ξ⟫_ℂ).re =
      finished (height k) b' * ‖V (.inr ()) x o‖^2 := by
  dsimp only
  rw [mask_born,finished,Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine (tag_some R h k V x (layer k S.card) (b' S) o).trans ?_
  simp only [at_end,ite_mul,zero_mul]

theorem display_none :
    let ξ := spread (stages V (layer k) (bits k)) x b'
    (⟪ξ,mask (display R h k) none ξ⟫_ℂ).re = working (height k) b' * ‖x‖^2 := by
  dsimp only
  rw [mask_born,working,Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  refine (tag_none R h k V x (layer k S.card) (b' S)).trans ?_
  simp only [at_end,ite_mul,zero_mul]

#print axioms display_some
#print axioms display_none

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
