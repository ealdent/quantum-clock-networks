import Formal.ClockPortAverageLinear

/-!
Finite polarization by signs. Summing against the product of all signs kills every choice missing a label and counts each permutation with the same weight.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}

def sign (s : I → Bool) (i : I) : ℂ := if s i then -1 else 1
def parity (s : I → Bool) := ∏ i, sign s i
def reverse (j : I) (s : I → Bool) (i : I) := if i=j then !(s i) else s i

omit [Fintype I] in
theorem twice (j : I) (s : I → Bool) : reverse j (reverse j s) = s := by
  funext i
  by_cases e : i=j <;> simp [reverse,e]

def flip (j : I) : Equiv.Perm (I → Bool) where
  toFun := reverse j
  invFun := reverse j
  left_inv := twice j
  right_inv := twice j

theorem odd (j : I) (s : I → Bool) : parity (flip j s) = -parity s := by
  have h : ∏ i ∈ univ.erase j, sign (flip j s) i = ∏ i ∈ univ.erase j, sign s i := by
    refine prod_congr rfl fun i p => ?_
    simp [sign,flip,reverse,(mem_erase.mp p).1]
  have e : sign (flip j s) j = -sign s j := by cases p : s j <;> simp [sign,flip,reverse,p]
  rw [parity,parity,← prod_erase_mul _ _ (mem_univ j),← prod_erase_mul _ (sign s) (mem_univ j),
    h,e,mul_neg]

theorem even (s : I → Bool) : parity s * parity s = 1 := by
  rw [parity,← prod_mul_distrib]
  exact prod_eq_one fun i _ => by unfold sign; split <;> simp

def factor (f : I → I) := ∑ s : I → Bool, parity s * ∏ i, sign s (f i)

theorem absent {f : I → I} (h : ¬ Function.Surjective f) : factor f = 0 := by
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨j,q⟩ := h
  have z : factor f = -factor f := by
    rw [factor,← sum_neg_distrib]
    refine Fintype.sum_equiv (flip j) _ _ (fun s => ?_)
    have k : ∏ i, sign (flip j s) (f i) = ∏ i, sign s (f i) := by
      exact prod_congr rfl fun i _ => by simp [sign,flip,reverse,q i]
    rw [k,odd,neg_mul,neg_neg]
  linear_combination z / 2

theorem present (p : Equiv.Perm I) : factor (fun i => p i) = (Fintype.card (I → Bool) : ℂ) := by
  have e (s : I → Bool) : (∏ i, sign s (p i)) = parity s := Equiv.prod_comp p _
  simp only [factor,e,even,sum_const,card_univ,nsmul_eq_mul,mul_one]

end ClockNetwork.PortAverage
