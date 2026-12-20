import Formal.ClockAbstainLimit

/-!
The fourth-root average keeps just the diagonal and
exchange entries. Write this identity for an arbitrary
single conclusive effect. No conditioning or division
by its probability of firing is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness Real
open Frozen (pop)
open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

def raw (M : Operator (Z × Z)) (v : Mat (Z × Z)) (x : Z × Z) :=
  (mat M x x * v x x).re + (edge M x x.swap * v x.swap x).re

theorem cancel (a : x ≠ y) (b : y ≠ x.swap) :
    multiplier (fun k : Key Z => tag (code k)) y x = 0 := by
  exact cleared (fun _ _ => 1) x y a b one_ne_zero one_ne_zero

theorem average (M : Operator (Z × Z)) (v : Mat (Z × Z)) :
    ∑ k : Key Z, BinaryStates.probability M (rotate (tag (code k)) v) =
      (Fintype.card (Key Z):ℝ) * ∑ x, raw M v x := by
  rw [ExchangeRead.average,mul_sum]
  let n : ℂ := Fintype.card (Key Z)
  let g := fun k : Key Z => tag (code k)
  have u : ∀ k, UnitPhases (g k) := fun k => tag_unit (unit_code k)
  apply sum_congr rfl
  intro x _
  have q (y : Z × Z) : mat M x y * (multiplier g y x * v y x) =
      (if y=x then n * (mat M x x * v x x) else 0) +
      (if y=x.swap then n * (edge M x x.swap * v x.swap x) else 0) := by
    by_cases e : y=x
    · subst y
      rw [same u x x (fun _ => rfl),if_pos rfl]
      by_cases k : x=x.swap
      · rw [if_pos k,edge,if_pos k,zero_mul,mul_zero,add_zero,mul_left_comm]
      rw [if_neg k,add_zero,mul_left_comm]
    rw [if_neg e,zero_add]
    by_cases k : y=x.swap
    · subst y
      rw [if_pos rfl,same u _ _ (fun _ => mul_comm ..),edge,if_neg (Ne.symm e)]
      unfold n;ring
    rw [if_neg k,cancel (Ne.symm e) k,zero_mul,mul_zero]
  change ∑ y, (mat M x y * (multiplier g y x * v y x)).re = _
  rw [← Complex.re_sum]
  simp only [q,sum_add_distrib,sum_ite_eq',mem_univ,if_true,Complex.add_re,n,
    ← Complex.ofReal_natCast,Complex.re_ofReal_mul,raw,mul_add]

end ClockNetwork.Abstain
