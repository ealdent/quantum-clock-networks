import TorusCanonicalAutonomousStatistics
/-! # Elapsed scale decoded from two stamps without the entry phase -/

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


variable {φ : Type} [Fintype φ]
variable (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (ha : 0 < a) (θ : φ → ℝ) (z : φ → ℂ) (x : Fock.Space)

open scoped Classical

def elapsed (a : ℝ) (k : ℕ) (j : ℕ) : ℝ := tick a k * (1+j)

omit [Fintype φ] in
theorem delay_at {θ : ℝ} (hθ : Phase a θ) (hk : 2 ≤ k) (o : Reports R h k) :
    (following ha θ k (mark o.1.1) (mark o.2.1)).val - (line ha θ k (mark o.1.1)).val =
      elapsed a k (mark o.2.1) := (elapsed_on_record ha hθ hk o).1

/-- A check that uses only the delivered output. Both impulses must have
fired before timeout, and their measured separation must pass the test. -/
def accepted (o : Reports R h k) : Prop :=
  mark o.1.1 < k ∧ mark o.2.1 < k ∧
    |elapsed a k (mark o.2.1) - (t.val-r.val)| ≤ 4 * spacing a k

def failure : ℝ := seen R n q d y h β r t l v k ha θ z x none +
  ∑ o : Reports R h k, if accepted R h r t k o then 0 else seen R n q d y h β r t l v k ha θ z x (some o)

omit [Fintype φ] in
theorem miss_single {θ : ℝ} (hθ : Phase a θ) (hk : 2 ≤ k) :
    (∑ o : Reports R h k, if accepted R h r t k o then 0 else
        Trigger.weight R n q d y h β r t l v k (line ha θ k) (following ha θ k) x o) ≤
      alarms R n q d y h β r t l v k (line ha θ k) (following ha θ k) x (spacing a k) := by
  rw [←guarded_alarms]
  refine Finset.sum_le_sum fun o _ => ?_
  unfold missed
  split
  · next hyes =>
    rw [Trigger.weight,Successive.born]
    exact mul_nonneg (sq_nonneg _) (by split <;> norm_num)
  · next hno =>
    split
    · next hh =>
      exfalso
      refine hno ⟨hh.1.1,hh.2.1,?_⟩
      rw [←delay_at R h k ha hθ hk o]
      have h₁ := abs_le.mp hh.1.2
      have h₂ := abs_le.mp hh.2.2
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [mul_one]

theorem seen_obeys (o : Reports R h k)
    (ho : 0 < seen R n q d y h β r t l v k ha θ z x (some o)) :
    obeys R h r o.1.1 ∧ obeys R h t o.2.1 := by
  rw [seen_complete] at ho
  by_contra hno
  apply ho.not_ge
  refine mul_nonpos_of_nonneg_of_nonpos (success_mem _ _).1 ?_
  refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
  exact le_of_not_gt fun hi => hno (weight_obeys hi)

#print axioms delay_at
#print axioms miss_single
#print axioms seen_obeys

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
