import TorusCanonicalTriggerGuard
/-! # Exact timeout accounting without any deadline intervention -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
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
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}

variable {e : ℝ}

theorem timely_weight {o : Reports R h k}
    (h₁ : mark o.1.1 < k) (h₂ : mark o.2.1 < k) :
    weight R n q d y h β r t l v k g f x o =
      prob R n q d y h β r t l v k g f x o := by
  simp only [weight,born,guarded,if_pos h₁,if_pos (And.intro h₁ h₂),prob]

/-- Withholding the probe on timeouts does not change the joint probability
of missing the timing window, even before taking any limits. -/
theorem guarded_alarms (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) (e : ℝ) :
    ∑ o, weight R n q d y h β r t l v k g f x o * missed r t e k g f o.1.1 o.2.1 =
      alarms R n q d y h β r t l v k g f x e := by
  have he := (weight_total R n q d y h β r t l v k g f x).trans
    (prob_sum R n q d y h β r t l v k g f x).symm
  apply sub_eq_zero.mp
  unfold alarms
  rw [← Finset.sum_sub_distrib]
  have hs : (∑ o, weight R n q d y h β r t l v k g f x o -
      ∑ o, prob R n q d y h β r t l v k g f x o) = 0 := sub_eq_zero.mpr he
  rw [← hs,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro o _
  unfold missed
  split
  · next ht => rw [timely_weight ht.1.1 ht.2.1]; ring
  · simp

theorem guard_cost (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) (e : ℝ) :
    ∑ o, |weight R n q d y h β r t l v k g f x o - prob R n q d y h β r t l v k g f x o| ≤
      2 * alarms R n q d y h β r t l v k g f x e := by
  rw [two_mul]
  conv_rhs => lhs; rw [← guarded_alarms]
  unfold alarms
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o _ => ?_
  unfold missed
  split
  · next ht => rw [timely_weight ht.1.1 ht.2.1]; simp
  · rw [mul_one,mul_one,weight,prob,born,born]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _)])

#print axioms timely_weight
#print axioms guarded_alarms
#print axioms guard_cost

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
