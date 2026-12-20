import Formal.ClockLampDecisionBayes

/-!
With the same time probabilities in both preparations, the
two light outcomes give opposite differences on each row.
This removes the factor of two in total variation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDecision
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial
variable {A : Type} [Fintype A]

def joint (p : Results A) (i : A × ZMod 2) := p i.1 i.2

def value (δ : A → ℝ) := 1/2 + (∑ i, |δ i|)/2

def diff (p n : Results A) (i : A) := p i 0 - n i 0

variable {p n : Results A} {r : A → ℝ}
theorem law (t : ∑ i, r i = 1) (h : ∀ i, ∑ j, p i j = r i) :
    ∑ i, joint p i = 1 := by
  simp only [Fintype.sum_prod_type,joint,h,t]

theorem lamp (t : ∑ i, r i = 1) (h : ∀ i, ∑ j, p i j = r i)
    (g : ∀ i, ∑ j, n i j = r i) :
    IsGreatest {s | ∃ d, admissible d ∧ score (joint p) (joint n) d = s} (value (diff p n)) := by
  have m := bayes (joint p) (joint n)
  have e (i : A) :
      ∑ j, |joint p (i,j) - joint n (i,j)| = 2*|diff p n i| := by
    have l : (univ : Finset (ZMod 2)) = {0,1} := by decide
    have a := (h i).trans (g i).symm
    simp [l] at a
    have k : p i 1 - n i 1 = -(p i 0 - n i 0) := by linarith
    simp [l,joint,diff,k,two_mul]
    exact abs_sub_comm _ _
  rw [absolute _ _ (law t h) (law t g),Fintype.sum_prod_type] at m
  simp only [e,← mul_sum] at m
  convert m using 1
  unfold value
  ring

end ClockNetwork.LampDecision
