import Formal.ClockGridLawMeasurement
import Formal.ClockOddPathClassification

/-!
The uniform lottery over the d−1 ordered triples has mean gain equal to a sum of squares. Its zero set consists exactly of reflection-symmetric preparations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinFamily
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open UnitaryClock (Model)
open ShellSign (Allowed)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {d : I → ℝ} {l : J → ℝ} {t s a b : ℝ}
open RelativeClock (Order parity mark Ports success)
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {n : ℕ} {δ : ℝ}
open TwinMinimum (Query rate)
open OddTrial (limits)
open GridLaw (Safe dates)
open RayFrame (Normal)
variable {A : Type} {f : A → X → ℂ} {s₀ : ℝ}
variable {W R : Mat (X × X)}

def triple (n : ℕ) (t : ℝ) (i : Fin (n+1)) := dates t (i.val+1)

def gain (C : Model U) (x : X → ℂ) (n : ℕ) (t : ℝ) :=
  (∑ i : Fin (n+1), 2 * (mark C x (triple n t i))^2 / 3) / (n+1:ℝ)

theorem square (G : ℕ → ℝ) :
    0 < (∑ i : Fin (n+1), 2 * (G (i.val+1))^2 / 3) / (n+1:ℝ) ↔
      ∃ k, 0 < k ∧ k < n+2 ∧ G k ≠ 0 := by
  have w : 0 < (n+1:ℝ) := by positivity
  rw [div_pos_iff_of_pos_right w]
  constructor
  · intro a
    obtain ⟨i,_,v⟩ := exists_ne_zero_of_sum_ne_zero a.ne'
    exact ⟨i.val+1,by omega,by omega,fun j => v (by rw [j]; norm_num)⟩
  rintro ⟨_|k,b,l,z⟩
  · omega
  refine sum_pos' (fun i _ => by positivity) ⟨⟨k,by omega⟩,mem_univ _,?_⟩
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero z)) (by norm_num)

theorem positive (C : Model U) (e : dot x x = 1)
    (r : Fintype.card X ≤ n+2) (h : Safe t (n+2)) :
    0 < gain C x n t ↔ ¬ OddLag.Balanced C x := by
  rw [GridLaw.criterion C e (by omega) r h]
  exact square (n:=n) (fun j => mark C x (dates t j))

theorem continuous_mark (C : Model U) (t : ℝ) (k : ℕ) :
    Continuous (fun x => mark C x (dates t k)) := by
  simp only [RelativeClock.mark,GridLaw.edge,GridLaw.point,OddPower.triangle]
  exact Complex.continuous_im.comp (((OddTrial.wave C _).mul (OddTrial.wave C _)).mul
    (OddTrial.wave C _).star)

theorem continuous_gain (C : Model U) (n : ℕ) (t : ℝ) :
    Continuous (fun x => gain C x n t) := by
  exact (continuous_finset_sum _ fun i _ => (continuous_const.mul
    ((continuous_mark C t (i.val+1)).pow 2)).div_const _).div_const _

end ClockNetwork.TwinFamily
