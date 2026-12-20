import Formal.ClockScheduleGapLock

/-!
Find a cross-residue pair tied to the difference of two gaps from within residues. The required integer multiplier is at most the quadratic axis parameter.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ScheduleGap
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site band)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {m d r n : ℕ}
variable {z : I → J → ℂ} {i j : J} {x y : I}
variable {A : Fin m → Fin d → ℂ} {k l : Fin d}
variable {a b c f : ℂ} {B : ℝ}
variable {G : Fin d → ℝ} {u v w y' : Fin d} {τ : Fin m → ℝ} {N D : ℕ}
open QuadraticLadder (left)
variable {L : ℕ}


theorem ordered (p : 3 ≤ m) (q : 1 ≤ L) (b : 2*m ≤ d) :
    ∃ k l : Fin d, ∃ n : ℕ, k.val%m ≠ l.val%m ∧ l.val ≤ k.val ∧ k.val < 2*m ∧
      L = k.val+l.val+2*m*n := by
  obtain ⟨i,j,x,n,e⟩ := BentMaximum.pair p q (le_refl (2*m))
  rcases le_total j.val i.val with u|u
  · exact ⟨i.castLE b,j.castLE b,n,x,u,i.isLt,e⟩
  exact ⟨j.castLE b,i.castLE b,n,Ne.symm x,u,j.isLt,by dsimp;omega⟩

theorem formula (p : 0 < D) (k l : Fin d) :
    left d D k - left d D l =
      ((k.val:ℝ)-l.val)*(((D+d-1:ℕ):ℝ)-k.val-l.val)*(1/(D:ℝ)) := by
  have h := BentMaximum.parabola p (Nat.zero_lt_of_lt k.isLt) 1 k l
  exact (mul_one (left d D k-left d D l)).symm.trans h

theorem quadratic (p : 3 ≤ m) (b : 2*m ≤ d) (z : 0 < D) :
    Lock m (D+d-1) (left d D) := by
  obtain ⟨k,l,n,v,t,f,e⟩ := ordered p (by omega : 1 ≤ D+d-1) b
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let x : Fin d := ⟨m,by omega⟩
  let y : Fin d := ⟨m+1,by omega⟩
  refine ⟨k,l,x,i,y,j,(k.val-l.val)*n,v,?_,?_,?_,?_⟩
  · simp [x,i]
  · simp [y,j]
  · exact (Nat.mul_le_mul_right n (show k.val-l.val ≤ 2*m by omega)).trans (by omega)
  rw [formula z,formula z,formula z,e,Nat.cast_mul (k.val-l.val),Nat.cast_sub t]
  simp only [i,j,x,y]
  push_cast
  ring

end ClockNetwork.ScheduleGap
