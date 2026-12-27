import Formal.ClockFullPeriodEcho

/-!
Exactly one turn around the cycle gives a nonreal product. Along all shorter prefixes a single phase increment matches the reverse record.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FullPeriod
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {f g : ℕ → X → ℂ} {U : Mat X} {v : X → ℂ}
variable {d n i j l m : ℕ} {z : ℂ}
variable {k : Fin (d+1)}

def reverse (k : Fin (d+1)) (z : ℂ) :=
  SignWindow.run (step k).conjTranspose (start k z)

theorem reflected (h : Minimum k z) (w : 0 < mass k z) :
    Mirror (orbit k z) (reverse k z) := SignWindow.mirror (valid k) (ready h w)

theorem back (h : Minimum k z) (w : 0 < mass k z) :
    Orbit (reverse k z) := opposite (valid k) (ready h w)

theorem silent (h : Minimum k z) (w : 0 < mass k z) (p : 2 ≤ d) (a : Complex.normSq z = 1) :
    ¬ Window (orbit k z) (reverse k z) d := by
  have u := source h w
  have v := back h w
  refine (phase_match u v).mpr ⟨_,NearSign.build u v
    (show Complex.normSq (z^2) = 1 by rw [map_pow,a,one_pow]) ?_⟩
  intro l b
  have c : SignWindow.lag (reverse k z) l = conj (echo k z l) := reflected h w 0 l
  rw [c]
  change echo k z l = _ * _
  rcases l with _|_|l
  · rw [echo,SignWindow.lag,u.normal,pow_zero,map_one,one_mul]
  · rw [head h w p,pow_one,map_mul,Complex.conj_ofReal,← mul_assoc,pow_two,mul_assoc z z,
      Complex.mul_conj,a,Complex.ofReal_one,mul_one]
  · rw [interior h w (by omega) b,map_zero,mul_zero]

theorem link (h : Minimum k z) (w : 0 < mass k z) (p : 2 ≤ d) (i : Fin (d+1)) :
    dot (orbit k z (finRotate (d+1) i).val) (orbit k z i.val) = conj (echo k z 1) := by
  by_cases q : i.val < d
  · obtain ⟨i,e⟩ := i
    change i < d at q
    rw [finRotate_of_lt q]
    change dot (orbit k z (i+1)) (orbit k z i) = _
    rw [← dual,stationary (source h w)]
    rfl
  have a : i = Fin.last d := Fin.ext (by simp only [Fin.val_last];omega)
  rw [a,finRotate_last,Fin.val_zero,Fin.val_last]
  exact last h w p

end ClockNetwork.FullPeriod
