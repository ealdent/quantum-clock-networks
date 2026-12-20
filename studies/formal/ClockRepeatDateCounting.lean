import Formal.ClockRepeatDatePayoff

/-!
Count permutations by the images of two specified positions. Every ordered pair of distinct images occurs twice.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) :=
  fun i j => Classical.propDecidable (i=j)

abbrev Port := Fin 4
abbrev Perm := Equiv.Perm Port

def pairs {K : Type} [AddCommMonoid K] (v : Port → Port → K) :=
  ∑ i, ∑ j, if i.val=j.val then 0 else v i j

theorem place (i j : Port) (h : i ≠ j) : ∃ p : Perm, p 2=i ∧ p 3=j := by
  let a := Equiv.swap 2 i
  have u : a 2 = i := Equiv.swap_apply_left _ _
  have b : a 2 ≠ a 3 := a.injective.ne (by change (2:Fin 4) ≠ 3; omega)
  have c : a 2 ≠ j := by rwa [u]
  exact ⟨Equiv.swap (a 3) j * a,(Equiv.swap_apply_of_ne_of_ne b c).trans u,
    Equiv.swap_apply_left _ _⟩

theorem reindex (p : Perm) (v : Port → Port → ℂ) :
    pairs (fun i j => v (p i) (p j)) = pairs v := by
  rw [pairs,pairs,← Equiv.sum_comp p (fun i => ∑ j, if i.val=j.val then 0 else v i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp p (fun j => if (p i).val=j.val then 0 else v (p i) j)]
  simp only [Fin.val_inj,p.injective.eq_iff]

theorem count (v : Port → Port → ℂ) : ∑ p : Perm, v (p 2) (p 3) = 2*pairs v := by
  let w := ∑ p : Perm, v (p 2) (p 3)
  have b (i j : Port) (h : i ≠ j) : (∑ p : Perm, v (p i) (p j)) = w := by
    obtain ⟨q,u,g⟩ := place i j h
    exact (Fintype.sum_equiv (Equiv.mulRight q) _ (fun p => v (p 2) (p 3))
      (fun p => by change _ = v (p (q 2)) (p (q 3)); rw [u,g]))
  have a : (∑ p : Perm, pairs (fun i j => v (p i) (p j))) = 12*w := by
    unfold pairs
    rw [sum_comm]
    have z (i : Port) : (∑ p : Perm, ∑ j : Port, if i.val=j.val then (0:ℂ) else v (p i) (p j)) =
        ∑ j : Port, if i.val=j.val then 0 else w := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      split
      next _ => exact sum_const_zero
      next e => simpa only [if_neg e] using b i j (fun x => e (congrArg Fin.val x))
    simp only [z]
    norm_num [Fin.sum_univ_four,show (2:Fin 4) ≠ 0 by omega, show (3:Fin 4) ≠ 0 by omega]
    ring
  simp only [reindex,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at a
  norm_num [Nat.factorial] at a
  change w = _
  linear_combination -a/12

end ClockNetwork.RepeatDate
