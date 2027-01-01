import TorusCanonicalTriggerBlock
/-! # The sequential port law at the two random stopping points -/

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

/-- Record-level ideal law. All dependence on the physical start is through
the two distributions of the first crossing and their selected grid points. -/
def forecast (R : Protocol P L Y) (q : Profile σ) (d : Slot) (y : X) (h : ℝ)
    (r t : Reading a) (l v : ℝ) (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a)
    (x : Fock.Space) (o : Reports R h k) : ℝ :=
  mass R h r k g o.1.1 * mass R h t k (f (mark o.1.1)) o.2.1 *
    law q d y s c (g (mark o.1.1)) (f (mark o.1.1) (mark o.2.1)) l v x o.1.2 o.2.2

def post (R : Protocol P L Y) (q : Profile σ) (d : Slot) (y : X) (h : ℝ)
    (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a)
    (x : Fock.Space) (o : Reports R h k) :=
  (amplitude R h r k g o.1.1 * amplitude R h t k (f (mark o.1.1)) o.2.1) •
    Successive.seat R h β (f k k)
      (updated q d y s c (g (mark o.1.1)) (f (mark o.1.1) (mark o.2.1)) l v x o.1.2 o.2.2)

theorem post_sq (R : Protocol P L Y) (q : Profile σ) (d : Slot) (y : X) (h : ℝ)
    (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a)
    (x : Fock.Space) (o : Reports R h k) :
    ‖post R q d y h β r t l v k g f x o‖^2 = forecast R q d y h r t l v k g f x o := by
  rw [post,norm_smul,norm_mul,mul_pow,mul_pow,LinearIsometry.norm_map]
  rfl

theorem sum_logs (R : Protocol P L Y) (h : ℝ) (k : ℕ) (F : Reports R h k → ℝ) :
    ∑ o, F o = ∑ z : Logs R h k, ∑ u : Logs R h k,
      ∑ i : Fin 2, ∑ j : Fin 2, F ((z,i),(u,j)) := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem forecast_sum (R : Protocol P L Y) (q : Profile σ) (d : Slot) (y : X) (h : ℝ)
    (r t : Reading a) (l v : ℝ) (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) :
    ∑ o, forecast R q d y h r t l v k g f x o = ‖x‖^2 := by
  rw [sum_logs]
  simp only [forecast,← Finset.mul_sum,law_total,← Finset.sum_mul,mass_one,mul_one,one_mul]

#print axioms post_sq
#print axioms sum_logs
#print axioms forecast_sum

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
