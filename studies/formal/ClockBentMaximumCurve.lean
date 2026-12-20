import Formal.ClockBentMaximumReflection

/-!
The second difference between the first three labels fixes twice the quadratic coefficient modulo a half-turn. Reflection forces a forbidden collision.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BentMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}
open QuadraticLadder (Freq)
variable {D : ℕ}
open BandMaximum (Cross rate guarantee)
open QuadraticLadder (left bow)
variable {L : ℕ}


def Parabola (d L : ℕ) (F : Site d → ℝ) (s t : ℝ) :=
  ∀ i j : Fin d, angle F s (i,i) (j,j) =
    ((i.val:ℝ)-j.val) * ((L:ℝ)-i.val-j.val) * t

theorem second (p : 3 ≤ m) (b : 2*m ≤ d) (e : Parabola d L F s t)
    (g : Cross m F s) : sin (2*m*t) = 0 := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let k : Fin d := ⟨2,by omega⟩
  have a := (g j i (by simp [j,i,Nat.mod_eq_of_lt (by omega : 1 < m)])).2
  have v := (g k j (by simp [k,j,Nat.mod_eq_of_lt (by omega : 1 < m),
    Nat.mod_eq_of_lt (by omega : 2 < m)])).2
  rw [e] at a v
  simp only [i,j,k,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] at a v
  obtain ⟨n,f⟩ := sin_eq_zero_iff.mp a
  obtain ⟨l,u⟩ := sin_eq_zero_iff.mp v
  apply sin_eq_zero_iff.mpr
  refine ⟨n-l,?_⟩
  rw [Int.cast_sub,sub_mul,f,u]
  ring

theorem obstruction (p : 3 ≤ m) (q : 1 ≤ L) (b : 2*m ≤ d) (e : Parabola d L F s t) :
    ¬ Cross m F s := by
  intro g
  obtain ⟨n,u⟩ := sin_eq_zero_iff.mp (second p b e g)
  obtain ⟨i,j,l,k,f⟩ := pair p q b
  apply (g i j l).1
  rw [e]
  apply sin_eq_zero_iff.mpr
  refine ⟨((i.val:ℤ)-j.val)*k*n,?_⟩
  rw [Int.cast_mul,mul_assoc,u,f]
  push_cast
  ring

theorem parabola (u : 0 < D) (b : 0 < d) (s : ℝ) :
    Parabola d (D+d-1) (Freq d D) s (s/D) := by
  intro i j
  change (left d D i - left d D j)*s = _
  rw [Nat.cast_sub (by omega : 1 ≤ D+d),Nat.cast_add,Nat.cast_one]
  have a (x : Fin d) := QuadraticLadder.scale u x
  simp only [bow,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_one] at a
  have w : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr u.ne'
  field_simp
  linear_combination s*(a i) - s*(a j)

end ClockNetwork.BentMaximum
