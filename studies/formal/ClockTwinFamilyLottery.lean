import Formal.ClockTwinFamilyDevice

/-!
The operational detector with ticket weight 1/(d−1) is a member of the general continuous class. This also verifies its six-input cap and the normalization of the contrast.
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

open TwinCompass (device)

def entry (X : Type) [Fintype X] (d : Fin 3 → ℝ) (w : ℝ) :=
  TwinMinimum.branch d d (device X X) w

theorem six (X : Type) [Fintype X] (d : Fin 3 → ℝ) (w : ℝ) :
    (entry X d w).cost = 6 := by
  simp [Query.cost,entry,TwinMinimum.branch]

theorem scale (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ)
    (a b u : ℝ) (W R : Mat (X × X)) :
    (entry X d u).payoff C x C x a b W R = u * (entry X d 1).payoff C x C x a b W R := by
  simp only [Query.payoff,TwinMinimum.contrast,entry,TwinMinimum.branch,TwinMinimum.measured,
    one_mul,mul_sub,mul_add]

def menu (X : Type) [Fintype X] (n : ℕ) (t : ℝ) (i : Ticket n) :=
  entry X (triple n t i) (1/(n+1:ℝ))

theorem score (C : Model U) (e : dot x x = 1) (n : ℕ) (t a b : ℝ)
    (w : BasisChange W) (v : BasisChange R) :
    rate (menu X n t) C x C x a b W R = 1/2 + gain C x n t := by
  have p (i : Ticket n) :
      (menu X n t i).payoff C x C x a b W R / 4 =
      (2 * (mark C x (triple n t i))^2 / 3) / (n+1:ℝ) := by
    have j := one C e (triple n t i) a b w v
    rw [TwinMinimum.rate,Fintype.sum_unique,add_right_inj] at j
    rw [menu,scale,one_div,mul_div_assoc,entry,j,div_eq_inv_mul _ (n+1:ℝ)]
  rw [TwinMinimum.rate,gain,sum_div,sum_div]
  exact congrArg (1/2 + ·) (sum_congr rfl fun i _ => p i)

theorem build (e : Normal f) (l : Margin C f n t) {m : ℕ} (b : 6 ≤ m) :
    Possible C f m := by
  obtain ⟨ε,u,w⟩ := l
  refine ⟨Ticket n,inferInstance,menu X n t,0,0,1/2+ε,fun i => ?_,
    lt_add_of_pos_right _ u,fun i W r R s => ?_⟩
  · rw [menu,six]
    exact b
  rw [score C (e i) n t _ _ r.1 s.1]
  exact add_le_add_left (w i) _

end ClockNetwork.TwinFamily
