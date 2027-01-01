import TorusCanonicalAutonomousLoss
import TorusCanonicalAutonomousTiming
/-! # Comparison with the full stopped tape law -/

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

open scoped Classical

def clockFailure (R : Protocol P L Y) (h : ℝ) (r t : Reading a) (k : ℕ)
    (ξ : Deck φ (Console R h k)) := image R h k ξ none +
    ∑ o : Reports R h k, if accepted R h r t k o then 0 else image R h k ξ (some o)

def portsRead (R : Protocol P L Y) (h : ℝ) (k : ℕ)
    (ξ : Deck φ (Console R h k)) (B : Set (Fin 2 × Fin 2)) :=
  ∑ o : Reports R h k, if (o.1.2,o.2.2) ∈ B then image R h k ξ (some o) else 0

theorem Shows.exact_loss (H : Shows R n q d y h β r t l v k ha θ z x ξ)
    (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1)
    : ∑ o, |image R h k ξ (some o) - reportLaw R n q d y h β r t l v k ha θ z x o| =
      image R h k ξ none := by
  obtain ⟨hb,hp⟩ := H.erasure hz hx
  have ht : ∑ o, reportLaw R n q d y h β r t l v k ha θ z x o = 1 := report_total hz hx
  calc
    _ = ∑ o, image R h k ξ none * reportLaw R n q d y h β r t l v k ha θ z x o := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp,sub_mul,one_mul,sub_right_comm,sub_self,zero_sub,abs_neg,
        abs_of_nonneg (mul_nonneg hb.1 (report_nonnegative _))]
    _ = _ := by rw [←Finset.mul_sum,ht,mul_one]

theorem report_gap (hz : ∑ i, ‖z i‖^2 = 1)
    (F : ∀ i, Accurate R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x ε) :
    ∑ o, |reportLaw R n q d y h β r t l v k ha θ z x o - blueprint R q d y h r t l v k ha θ z x o| ≤ 3*ε := by
  let Q := fun i o => Trigger.weight R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x o -
    Trigger.reference R q d y h r t l v k (line ha (θ i) k) (following ha (θ i) k) x o
  have hh : (∑ i, ‖z i‖^2 * ∑ o, |Q i o|) ≤ 3*ε := average_bound hz fun i => (F i).guard_joint.le
  refine le_trans ?_ hh
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [reportLaw,blueprint,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]

theorem Shows.total_error (H : Shows R n q d y h β r t l v k ha θ z x ξ)
    (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1)
    (F : ∀ i, Accurate R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x ε) :
    image R h k ξ none +
      ∑ o, |image R h k ξ (some o) - blueprint R q d y h r t l v k ha θ z x o| ≤ 2*ceiling k + 3*ε := by
  have hb := (H.erasure hz hx).1.2
  have hh : (∑ o, |image R h k ξ (some o) - blueprint R q d y h r t l v k ha θ z x o|) ≤
      image R h k ξ none + 3*ε := by
    conv_rhs => lhs; rw [← H.exact_loss hz hx]
    refine le_trans ?_ (add_le_add_left (report_gap hz F) _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
  linarith

theorem Shows.timing (H : Shows R n q d y h β r t l v k ha θ z x ξ)
    (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1)
    (hθ : ∀ i, Phase a (θ i)) (hk : 2 ≤ k)
    (F : ∀ i, Accurate R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x ε) :
    clockFailure R h r t k ξ ≤ ceiling k + ε := by
  obtain ⟨hb,hp⟩ := H.erasure hz hx
  let T (i : φ) (o : Reports R h k) :=
    if accepted R h r t k o then (0:ℝ) else Trigger.weight R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x o
  have hs : (∑ i, ‖z i‖^2 * ∑ o, T i o) ≤ ε := average_bound hz fun i =>
    (miss_single R n q d y h β r t l v k ha x (hθ i) hk).trans (F i).timing.le
  refine add_le_add hb.2 (le_trans ?_ hs)
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun o _ => ?_
  unfold T
  split
  · simp
  rw [hp]
  exact mul_le_of_le_one_left (report_nonnegative _) (by linarith [hb.1])

#print axioms Shows.exact_loss
#print axioms report_gap
#print axioms Shows.total_error
#print axioms Shows.timing

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
