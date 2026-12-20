import Formal.ClockBandReadPair

/-!
At fixed window and hidden modes, move the offset in
opposite directions on the two inputs. After removing a
constant unit-modulus factor this is a geometric sequence
times the physical delay.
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


def startFactor (w : Window d r) (m l : Fin r) (e : Bool) :=
  (root d ^ m.val) ^ (w.1.val + 2*r) *
    (tone e w.2.val * (root d ^ l.val) ^ w.2.val)

theorem magnitude (w : Window d r) (m l : Fin r) (e : Bool) :
    ‖startFactor w m l e‖ = 1 := by
  simp only [startFactor,norm_mul,norm_pow,root_unit,tone_unit,one_pow,one_mul]

theorem power (i : Fin d) (k : ℕ) :
    atom d k (i,i) = (root d ^ k) ^ i.val := by
  rw [BandClock.diagonal,node,pow_right_comm]

theorem descending (w : Window d r) (m : Fin r) (a : Path r) :
    (root d ^ m.val) ^ (lo w a).val =
      (root d ^ m.val) ^ (w.1.val + 2*r) * (conj (root d ^ m.val)) ^ offset a := by
  have b : w.1.val + 2*r = (lo w a).val + offset a := by
    have := support a
    simp only [lo];omega
  rw [b,pow_add,mul_assoc,← mul_pow,root_cancel,one_pow,mul_one]

theorem ascending (w : Window d r) (a : Path r) (e : Bool) :
    tone e (hi w a).val = tone e w.2.val * tone e (offset a) := by
  rw [hi,BandFilter.tone,BandFilter.tone,BandFilter.tone,Nat.cast_add,add_mul,ToneRead.add]

theorem geometric (w : Window d r) (m l : Fin r) (e : Bool) (a : Path r) :
    pair d m l e (place d r w a) =
      startFactor w m l e * ratio d l m ^ offset a * tone e (offset a) := by
  change atom d m.val (lo w a,lo w a) *
    (tone e (hi w a).val * atom d l.val (hi w a,hi w a)) = _
  rw [power,power,descending w m a,ascending,startFactor,ratio,mul_pow,
    show (hi w a).val = w.2.val + offset a by rfl,pow_add]
  ring

end ClockNetwork.BandRead
