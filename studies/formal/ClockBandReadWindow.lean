import Formal.ClockBandReadInterval

/-!
A wrong label gives exactly zero for each pair of
hidden modes separately. A correct label gives a
window-independent squared modulus.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandRead
open Readout Resonance Register Offset Apparatus Grouped

open BandFilter BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}
variable {w : Window d r} {a : Path r}


def argument (d : ℕ) (m l : Fin r) (f e : Bool) :=
  if f = e then ratio d l m else -ratio d l m

theorem powers (d : ℕ) (m l : Fin r) (f e : Bool) (k : ℕ) :
    argument d m l f e ^ k = ratio d l m ^ k * (undo f k * tone e k) := by
  by_cases p : f = e
  · rw [argument,if_pos p,p,correct,mul_one]
  rw [argument,if_neg p,show e = !f by cases e <;> cases f <;> simp_all,wrong,
    neg_eq_neg_one_mul,mul_pow,mul_comm]

theorem amplitude (w : Window d r) (m l : Fin r) (f e : Bool) :
    BandFilter.amplitude d r f (pair d m l e ∘ place d r w) =
      startFactor w m l e * filterValue d r (argument d m l f e) := by
  rw [BandFilter.apply,filterValue,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Function.comp_apply,geometric,powers]
  ring

def gain (d : ℕ) (m l : Fin r) := Complex.normSq (filterValue d r (ratio d l m))

theorem intensity (w : Window d r) (m l : Fin r) (f e : Bool) :
    Complex.normSq (BandFilter.amplitude d r f (pair d m l e ∘ place d r w)) =
      if f = e then gain d m l else 0 := by
  rw [amplitude,Complex.normSq_mul,Complex.normSq_eq_norm_sq (startFactor ..),magnitude,
    one_pow,one_mul,argument]
  by_cases p : f=e
  · rw [if_pos p,if_pos p];rfl
  rw [if_neg p,if_neg p,rejects,map_zero]

theorem measured (d : ℕ) (m l : Fin r) (f e : Bool) :
    mean (reader d r f) (pair d m l e) =
      if f = e then ((d-2*r:ℕ):ℝ)^2 * gain d m l else 0 := by
  rw [BandFilter.reader,BandFilter.measured]
  simp only [intensity,sum_const,card_univ,BandFilter.count,nsmul_eq_mul,Nat.cast_pow,mul_ite,mul_zero]

end ClockNetwork.BandRead
