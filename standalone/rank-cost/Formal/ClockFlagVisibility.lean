import Formal.ClockFlagTrace

/-!
Model partial loss of phase by random sign on the idle
flag. This acts on the complete two-register space and
leaves every computational-basis probability unchanged.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {d : ℕ} [NeZero d]

open scoped ComplexConjugate

def sign (a : ℝ) (w : Window d → ℂ) (z : Window d) :=
  if z.1 then w z else (a:ℂ)*w z

omit [NeZero d] in
theorem flip_preserves (w : Window d → ℂ) (z : Window d) :
    Complex.normSq (sign (-1) w z) = Complex.normSq (w z) := by
  cases h : z.1 <;> simp [sign,h]

theorem sign_idle (a : ℝ) : sign a (idle d) = (a:ℂ) • idle d := by
  funext z
  cases z with
  | mk b j => cases b <;> simp [sign,idle,packet]

omit [NeZero d] in
theorem sign_tag (a : ℝ) (i : ZMod d) : sign a (tag 1 i) = tag a i := by
  funext z
  cases z with
  | mk b j => cases b <;> simp [sign,tag,packet]

variable {r : ℕ} [NeZero r] (Q : Meter r (Window d)) (k : ZMod r)
def expect (u : Window d → ℂ) := (Q.effect k u u).re
def noisy (η : ℝ) (u : Window d → ℂ) :=
  ((1+η)*expect Q k u + (1-η)*expect Q k (sign (-1) u))/2

theorem noisy_scaling (η : ℝ) : Quad (noisy Q k η) := by
  intro c v
  have e : sign (-1) (c • v) = c • sign (-1) v := by
    funext z
    simp only [sign,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  simp only [noisy,e,expect,Witness.scale_effect]
  ring

theorem noisy_idle (η : ℝ) : noisy Q k η (idle d) = expect Q k (idle d) := by
  rw [noisy,sign_idle]
  simp only [expect,Witness.scale_effect,Complex.normSq_ofReal]
  ring

theorem quadratic (a : ℝ) (i : ZMod d) :
    expect Q k (tag a i) =
      a^2*expect Q k (idle d) + expect Q k (label i) +
        2*a*(Q.effect k (idle d) (label i)).re := by
  have h : tag a i = fun z => (a:ℂ)*idle d z+1*label i z := by
    rw [as_sum];simp only [one_mul];rfl
  rw [expect,h,Q.left,Q.linear,Q.linear,expect,expect]
  simp only [map_one,one_mul,Complex.conj_ofReal]
  rw [← Q.adjoint k (idle d) (label i)]
  simp only [Complex.add_re,Complex.re_ofReal_mul,Complex.conj_re]
  ring

theorem noisy_tag (η : ℝ) (i : ZMod d) :
    noisy Q k η (tag 1 i) =
      (1-η^2)*expect Q k (idle d) + expect Q k (tag η i) := by
  rw [noisy,sign_tag,quadratic,quadratic,quadratic]
  ring

end ClockNetwork.Flag
