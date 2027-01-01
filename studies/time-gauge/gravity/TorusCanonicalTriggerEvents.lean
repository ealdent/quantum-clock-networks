import TorusCanonicalTriggerCompare
/-! # Observable port probabilities and timeouts under the nonlinear evolution -/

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

open scoped Classical
variable {e : ℝ}

def alarms (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) (e : ℝ) : ℝ :=
  ∑ o, prob R n q d y h β r t l v k g f x o * missed r t e k g f o.1.1 o.2.1

theorem late_bound (H : Near R n q d y C h) (hr : Reaches q d y s c a C K Y)
    (hm : Pair.Matched s β) (hx : x ∈ K) (hx₁ : ‖x‖ = 1)
    (hl : |l| ≤ C) (hv : |v| ≤ C) (hn : 0 < R.steps h) (hw : Windows r t e k g f)
    (he : 0 < e) :
    alarms R n q d y h β r t l v k g f x e ≤ 6 * budget R h k + 2*k*risk R h e := by
  let F := forecast R q d y h r t l v k g f x
  let G (o : Reports R h k) := missed r t e k g f o.1.1 o.2.1
  have hed : ∑ o, F o * G o ≤ 2*k*risk R h e := by
    rw [sum_logs]
    simp only [F,G,forecast,← Finset.sum_mul,← Finset.mul_sum,law_total,hx₁,one_pow,mul_one]
    exact missed_ideal R h hn hw he
  refine le_trans ?_ (add_le_add (joint H hr hm hx hx₁ r t hl hv k g f) hed)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro o _
  simp only [G,F,missed]
  split
  · simp
  · rw [mul_one,mul_one]
    exact sub_le_iff_le_add.mp (le_abs_self _)

def ports (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) (B : Set (Fin 2 × Fin 2)) : ℝ :=
  ∑ o : Reports R h k, if (o.1.2,o.2.2) ∈ B then prob R n q d y h β r t l v k g f x o else 0

theorem ports_bound (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) (B : Set (Fin 2 × Fin 2)) :
    |ports R n q d y h β r t l v k g f x B - flags q d y s c r t l v x B| ≤
      ∑ o, |prob R n q d y h β r t l v k g f x o - reference R q d y h r t l v k g f x o| := by
  have he : (∑ o : Reports R h k, if (o.1.2,o.2.2) ∈ B then
      reference R q d y h r t l v k g f x o else 0) = flags q d y s c r t l v x B := by
    rw [sum_logs]
    have e (b : Prop) [Decidable b] (u v : ℝ) : (if b then u*v else 0) = u * (if b then v else 0) := by split <;> simp
    simp only [reference,e,← Finset.mul_sum,← Finset.sum_mul,mass_one,
      mul_one,one_mul,flags]
  rw [ports,← he,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  split
  · exact le_rfl
  · rw [sub_zero,abs_zero]; exact abs_nonneg _

#print axioms late_bound
#print axioms ports_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
