import TorusCanonicalTriggerTrack
/-! # Forward operation at an observed first crossing and exact joint POVM -/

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

abbrev Report (R : Protocol P L Y) (h : ℝ) (k : ℕ) := Logs R h k × Fin 2
abbrev Reports (R : Protocol P L Y) (h : ℝ) (k : ℕ) := Report R h k × Report R h k

/-- First print up to k tapes. Apply the fixed Kraus operator at the stop.
Afterwards advance to the next monitoring window, without another tape. -/
def block (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r : Reading a) (l : ℝ) (k : ℕ) (g : ℕ → Reading a)
    (finish : ℕ → Reading a) (o : Report R h k) : End :=
  Successive.move ρ w h β (g (mark o.1)) (finish (mark o.1)) *
    (fork (Successive.rotor P n q d y h l) o.2 * monitor R h β r k g o.1)

theorem block_complete (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r : Reading a) (l : ℝ) (k : ℕ) (g : ℕ → Reading a)
    (finish : ℕ → Reading a) : Complete (block R n q d y h β r l k g finish) := by
  have he : ∀ A B : End, star (A * B) = star B * star A := fun A B => star_mul A B
  have h₀ := (monitor_complete R h β r k g).thenDo
    (fork_complete (rotor_unitary P n q d y h l))
  unfold Complete
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h₀
  rw [block,he,mul_assoc,← mul_assoc (star (Successive.move ..)) (Successive.move ..),
    transport,one_mul]

/-- A single preparation. The second monitor starts on the actual output
of the first instrument. Both stopping branches include timeout. -/
def run (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (o : Reports R h k) : End :=
  block R n q d y h β t v k (f (mark o.1.1)) (fun _ => f k k) o.2 *
    block R n q d y h β r l k g (fun j => f j 0) o.1

private theorem adaptive {ι κ : Type} [Fintype ι] [Fintype κ] {A : ι → End}
    {B : ι → κ → End} (ha : Complete A) (hb : ∀ i, Complete (B i)) :
    Complete (fun o : ι × κ => B o.1 o.2 * A o.1) := by
  have he : ∀ A B : End, star (A * B) = star B * star A := fun A B => star_mul A B
  unfold Complete at *
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ha
  simp only [he,mul_assoc]
  simp_rw [← mul_assoc (star (B i _)) (B i _) (A i),← Finset.mul_sum,← Finset.sum_mul,
    hb i,one_mul]

theorem run_complete (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) : Complete (run R n q d y h β r t l v k g f) :=
  adaptive (block_complete ..) (B:=fun o : Report R h k =>
    block R n q d y h β t v k (f (mark o.1)) (fun _ => f k k)) (fun _ => block_complete ..)

theorem run_povm (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) :
    IsPOVM (fun i => outcome (run R n q d y h β r t l v k g f)
      ((Fintype.equivFin (Reports R h k)).symm i)) :=
  (run_complete ..).valid

def prob (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) (o : Reports R h k) : ℝ :=
  ev (R.live h β (g 0) x) (outcome (run R n q d y h β r t l v k g f) o)

theorem valid {o : Reports R h k}
    (ho : 0 < prob R n q d y h β r t l v k g f x o) :
    obeys R h r o.1.1 ∧ obeys R h t o.2.1 := by
  rw [prob,born,run,block,block] at ho
  constructor
  · apply monitor_obeys R h β r k g
    intro he
    simp [he] at ho
  · apply monitor_obeys R h β t k (f (mark o.1.1))
    intro he
    simp [he] at ho

theorem prob_sum (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) :
    ∑ o, prob R n q d y h β r t l v k g f x o = ‖x‖^2 := by
  simp only [prob,born,(run_complete ..).iso,R.live_norm]

#print axioms block_complete
#print axioms run_complete
#print axioms run_povm
#print axioms valid
#print axioms prob_sum

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
