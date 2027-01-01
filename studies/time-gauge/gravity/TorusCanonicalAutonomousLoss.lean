import TorusCanonicalAutonomousImage
import TorusCanonicalAutonomousScanner
/-! # The internal program changes the record law by one erasure probability -/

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


variable {φ : Type} [Fintype φ] {θ : φ → ℝ} {z : φ → ℂ} {ha : 0 < a}
    {ξ : Deck φ (Console R h k)}

def ceiling (k : ℕ) := (27/32:ℝ) ^ height k

def reportLaw (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (ha : 0 < a) (θ : φ → ℝ) (z : φ → ℂ) (x : Fock.Space) (o : Reports R h k) :=
  ∑ i, ‖z i‖^2 * Trigger.weight R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x o

theorem report_nonnegative (o : Reports R h k) : 0 ≤ reportLaw R n q d y h β r t l v k ha θ z x o := by
  unfold reportLaw
  simp_rw [Trigger.weight,Successive.born]
  positivity

theorem report_total (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    ∑ o, reportLaw R n q d y h β r t l v k ha θ z x o = 1 := by
  unfold reportLaw
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,weight_total,hx,one_pow,mul_one,hz]

theorem Shows.erasure (H : Shows R n q d y h β r t l v k ha θ z x ξ)
    (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    image R h k ξ none ∈ Set.Icc (0:ℝ) (ceiling k) ∧
    ∀ o : Reports R h k, image R h k ξ (some o) =
      (1 - image R h k ξ none) * reportLaw R n q d y h β r t l v k ha θ z x o := by
  obtain ⟨u',p',hp,hu,rfl⟩ := H
  rw [image_busy R n q d y h β r t l v k ha θ z x u' hz hx]
  refine ⟨⟨Finset.sum_nonneg fun _ _ => by split <;> positivity,working_bound hu hp⟩,?_⟩
  intro o
  rw [image_success,show 1 - working (height k) u' = finished (height k) u' from
    sub_eq_of_eq_add' (hu.weights (height k)).symm]
  rfl

theorem Shows.unit (H : Shows R n q d y h β r t l v k ha θ z x ξ)
    (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) : ‖ξ‖ = 1 := by
  obtain ⟨u',_,_,hu,rfl⟩ := H
  exact assembled_unit R n q d y h β r t l v k ha θ z x u' hu hz hx

theorem Shows.no_spurious (H : Shows R n q d y h β r t l v k ha θ z x ξ)
    (o : Reports R h k) (ho : 0 < image R h k ξ (some o)) :
    obeys R h r o.1.1 ∧ obeys R h t o.2.1 := by
  obtain ⟨u',p',_,hu,rfl⟩ := H
  have h₁ := (finished_unit hu (height k)).1
  rw [image_success] at ho
  by_contra hno
  refine ho.not_ge (mul_nonpos_of_nonneg_of_nonpos h₁ ?_)
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (le_of_not_gt fun hi => hno (weight_obeys hi))

theorem ceiling_small (R : Protocol P L Y) :
    Tendsto (fun h => ceiling (ticks R h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun h => height (ticks R h)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_atTop_mono (fun h => by unfold height; omega) (ticks_large R)
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 27/32) (by norm_num)).comp ht

#print axioms report_nonnegative
#print axioms report_total
#print axioms Shows.erasure
#print axioms Shows.unit
#print axioms Shows.no_spurious
#print axioms ceiling_small

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
