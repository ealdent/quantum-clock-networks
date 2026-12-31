import TorusCanonicalTriggerTiming
/-! # Decoupling of the sequential signal law from the monitoring records -/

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

variable {e η : ℝ}

/-- The desired table at the two fixed display thresholds. -/
def reference (R : Protocol P L Y) (q : Profile σ) (d : Slot) (y : X) (h : ℝ)
    (r t : Reading a) (l v : ℝ) (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a)
    (x : Fock.Space) (o : Reports R h k) : ℝ :=
  mass R h r k g o.1.1 * mass R h t k (f (mark o.1.1)) o.2.1 * law q d y s c r t l v x o.1.2 o.2.2

def gap (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r t r' t' : Reading a)
    (l v : ℝ) (x : Fock.Space) : ℝ :=
  ∑ i, ∑ j, |law q d y s c r' t' l v x i j - law q d y s c r t l v x i j|

theorem gap_bound (q : Profile σ) (d : Slot) (y : X) (s c : ℝ)
    (r t r' t' : Reading a) (l v : ℝ) (hx : ‖x‖ = 1) :
    gap q d y s c r t r' t' l v x ≤ 2 := by
  calc
    _ ≤ ∑ i, ∑ j, (law q d y s c r' t' l v x i j + law q d y s c r t l v x i j) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      unfold law
      exact abs_le.mpr ⟨by linarith [sq_nonneg (‖updated q d y s c r' t' l v x i j‖)],
        by linarith [sq_nonneg (‖updated q d y s c r t l v x i j‖)]⟩
    _ = _ := by simp only [Finset.sum_add_distrib,law_total,hx]; norm_num

def StableAt (q : Profile σ) (d : Slot) (y : X) (s c : ℝ) (r t : Reading a)
    (l v : ℝ) (x : Fock.Space) (e η : ℝ) : Prop :=
  ∀ r' t' : Reading a, |r'.val-r.val| ≤ 2*e → |t'.val-t.val| ≤ 2*e →
    gap q d y s c r t r' t' l v x ≤ η

theorem compare (R : Protocol P L Y) (h : ℝ) (hn : 0 < R.steps h)
    (hw : Windows r t e k g f) (he : 0 < e) (hx : ‖x‖ = 1)
    (hη : 0 ≤ η) (hs : StableAt q d y s c r t l v x e η) :
    ∑ o, |forecast R q d y h r t l v k g f x o -
      reference R q d y h r t l v k g f x o| ≤ η + 4*k*risk R h e := by
  have hh (z u' : Logs R h k) :
      gap q d y s c r t (g (mark z)) (f (mark z) (mark u')) l v x ≤
        η + 2 * missed r t e k g f z u' := by
    unfold missed
    split
    next ht => simpa using hs _ _ ht.1.2 ht.2.2
    next => exact (gap_bound _ _ _ _ _ _ _ _ _ _ _ hx).trans (by linarith)
  rw [sum_logs]
  calc
    _ ≤ ∑ z, ∑ u', mass R h r k g z * mass R h t k (f (mark z)) u' *
          (η + 2 * missed r t e k g f z u') := by
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun u' _ => ?_
      have hp := mul_nonneg (mass_pos R h r k g z) (mass_pos R h t k (f (mark z)) u')
      simp only [forecast,reference,← mul_sub,abs_mul,abs_of_nonneg hp,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hh z u') hp
    _ ≤ _ := by
      have eq (A B : ℝ) : A * (η + 2 * B) = A * η + A * B * 2 := by ring
      simp only [eq,Finset.sum_add_distrib,← Finset.sum_mul]
      have hf := missed_ideal R h hn hw he
      simp only [← Finset.mul_sum,mass_one,mul_one]
      linarith only [hf]

theorem full_bound (H : Near R n q d y C h) (hr : Reaches q d y s c a C K Y)
    (hm : Pair.Matched s β) (hx : x ∈ K) (hx₁ : ‖x‖ = 1)
    (hl : |l| ≤ C) (hv : |v| ≤ C) (hn : 0 < R.steps h) (hw : Windows r t e k g f)
    (he : 0 < e) (hη : 0 ≤ η) (hs : StableAt q d y s c r t l v x e η) :
    ∑ o, |prob R n q d y h β r t l v k g f x o -
      reference R q d y h r t l v k g f x o| ≤
      6 * budget R h k + (η + 4*k*risk R h e) := by
  refine le_trans ?_ (add_le_add (joint H hr hm hx hx₁ r t hl hv k g f)
    (compare R h hn hw he hx₁ hη hs))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_sub_le ..

#print axioms gap_bound
#print axioms compare
#print axioms full_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
