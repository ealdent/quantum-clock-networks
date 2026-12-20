import Formal.ClockQuadraticLadderLevels

/-!
Fixed-endpoint quadratic shifts retain the sum and the sum of squares. Thus even the sums allowing a repeated mark are unique.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.QuadraticLadder
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open Real
open GridRadius (code)
open FiniteLadder (OnGrid)
variable {τ ε : ℝ}


theorem scale (p : 0 < D) (i : Fin d) :
    (D:ℝ)*left d D i = ((D*(i.val:ℤ)+bow i:ℤ):ℝ) := by
  rw [left,code,mul_add,mul_div_cancel₀ _ (by positivity)]
  push_cast
  rfl

theorem roots (i j k l : Fin d) (p : i.val+j.val = k.val+l.val)
    (q : bow i+bow j = bow k+bow l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have a : (i.val:ℤ)+j.val = k.val+l.val := by exact_mod_cast p
  unfold bow at q
  have z : ((i.val:ℤ)-k.val)*(i.val-l.val) = 0 := by
    linarith only [q,congrArg (fun x : ℤ => x * (↑d-1+i.val-j.val-k.val-l.val)) a]
  rcases mul_eq_zero.mp z with y|y
  · left
    constructor <;> apply Fin.ext <;> omega
  right
  constructor <;> apply Fin.ext <;> omega

theorem pairs (u : 2*radius d < D) {i j k l : Fin d}
    (t : left d D i + left d D j = left d D k + left d D l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have g := congrArg ((D:ℝ) * ·) t
  have p : 0 < D := by omega
  simp only [mul_add,scale p] at g
  have a : (↑D*(i.val:ℤ)+bow i)+(↑D*j.val+bow j) =
      (↑D*k.val+bow k)+(↑D*l.val+bow l) := by exact_mod_cast g
  have b (x y z w : Fin d) (e : x.val+y.val < z.val+w.val) :
      (↑D*(x.val:ℤ)+bow x)+(↑D*y.val+bow y) < (↑D*z.val+bow z)+(↑D*w.val+bow w) := by
    have h : (x.val:ℤ)+y.val+1 ≤ z.val+w.val := by omega
    have v : (2:ℤ)*radius d < D := by exact_mod_cast u
    linarith only [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg D),
      (between x).2,(between y).2,(between z).1,(between w).1,v]
  have s := le_antisymm (le_of_not_gt fun e => (b k l i j e).ne a.symm)
    (le_of_not_gt fun e => (b i j k l e).ne a)
  apply roots i j k l s
  have r : (i.val:ℤ)+j.val = k.val+l.val := by exact_mod_cast s
  linarith only [a,congrArg ((D:ℤ)*·) r]

end ClockNetwork.QuadraticLadder
