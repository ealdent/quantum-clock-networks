import TorusCanonicalTriggerOrigin
/-! # Withhold both gravitational probes until their own clock tests pass -/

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
set_option maxHeartbeats 200000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g f : ℕ → Reading a}

/-- Restrict both probes to observed crossings. A first timeout inhibits
both probes, and a second timeout inhibits the second probe. Clock tapes
remain enabled and zero strength gives the identity port plus a null port. -/
def guarded (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (o : Reports R h k) : End :=
  run R n q d y h β r t (if mark o.1.1 < k then l else 0)
    (if mark o.1.1 < k ∧ mark o.2.1 < k then v else 0) k g f o

private theorem sum_after {ι : Type} [Fintype ι] {S : ι → End} (hs : Complete S)
    (X : End) : ∑ j, star (S j * X) * (S j * X) = star X * X := by
  have he : ∀ A B : End, star (A * B) = star B * star A := fun A B => star_mul A B
  unfold Complete at hs
  simp only [he,mul_assoc]
  simp_rw [← mul_assoc (star (S _)) (S _) X,← Finset.mul_sum,← Finset.sum_mul,hs,one_mul]

private theorem switched (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r : Reading a) (k : ℕ) (g : ℕ → Reading a)
    (finish : ℕ → Reading a) (l : ℕ → ℝ) :
    Complete (fun o : Report R h k =>
      block R n q d y h β r (l (mark o.1)) k g finish o) := by
  have he : ∀ A B : End, star (A * B) = star B * star A := fun A B => star_mul A B
  unfold Complete
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (monitor_complete R h β r k g)
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    (sum_after (fork_complete (rotor_unitary P n q d y h (l (mark i)))) (monitor R h β r k g i))
  simp only [block]
  rw [he,mul_assoc,← mul_assoc (star (Successive.move ..)) (Successive.move ..),
    transport,one_mul]

theorem guarded_complete (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) :
    Complete (guarded R n q d y h β r t l v k g f) := by
  unfold Complete
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (switched R n q d y h β r k g (fun i => f i 0) (fun i => if i < k then l else 0))
  have hi := switched R n q d y h β t k (f (mark i.1)) (fun _ => f k k)
    (fun j => if mark i.1 < k ∧ j < k then v else 0)
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    (sum_after hi (block R n q d y h β r (if mark i.1 < k then l else 0) k g (fun i => f i 0) i))
  simp only [guarded, run]

theorem guarded_povm (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) :
    IsPOVM (fun i => outcome (guarded R n q d y h β r t l v k g f)
      ((Fintype.equivFin (Reports R h k)).symm i)) :=
  (guarded_complete ..).valid

def weight (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) (o : Reports R h k) : ℝ :=
  ev (R.live h β (g 0) x) (outcome (guarded R n q d y h β r t l v k g f) o)

theorem weight_total (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) :
    ∑ o, weight R n q d y h β r t l v k g f x o = ‖x‖^2 := by
  simp only [weight,born,(guarded_complete ..).iso,R.live_norm]

theorem weight_obeys {f : ℕ → ℕ → Reading a} {o : Reports R h k}
    (ho : 0 < weight R n q d y h β r t l v k g f x o) :
    obeys R h r o.1.1 ∧ obeys R h t o.2.1 := by
  rw [weight,born,guarded,run,block,block] at ho
  constructor
  · apply monitor_obeys R h β r k g
    intro he
    simp [he] at ho
  · apply monitor_obeys R h β t k (f (mark o.1.1))
    intro he
    simp [he] at ho

#print axioms guarded_complete
#print axioms guarded_povm
#print axioms weight_total
#print axioms weight_obeys

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
