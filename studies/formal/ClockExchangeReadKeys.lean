import Formal.ClockExchangeReadBlock

/-!
A finite fourth-root average is enough. A single
coordinate rotation records whether the unordered pair
contains that coordinate zero, one, or two times.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

open SeparableClock (root modulus successor)
abbrev Key (Z : Type) := Z → ZMod 4
def code (d : Key Z) (i : Z) := root (d i)
def bump (i : Z) : Equiv.Perm (Key Z) := Equiv.addRight (fun j => if i=j then 1 else 0)
def spot (i j : Z) : ℂ := if i=j then Complex.I else 1
def color (i : Z) := tag (spot i)

omit [Fintype Z] in
theorem unit_code (d : Key Z) : UnitPhases (code d) := fun _ => modulus _

omit [Fintype Z] in
theorem unit_spot (i : Z) : UnitPhases (spot i) := by
  intro j;unfold spot;split_ifs <;> simp

omit [Fintype Z] in
theorem next_code (d : Key Z) (i j : Z) : code (bump i d) j = spot i j * code d j := by
  change root (d j + (if i=j then 1 else 0)) = _
  by_cases k : i=j <;> simp [code,spot,k,successor]

omit [Fintype Z] in
theorem next_color (d : Key Z) (i : Z) (x : Z × Z) :
    tag (code (bump i d)) x = color i x * tag (code d) x := by
  rw [color,tag,tag,tag,next_code,next_code,mul_mul_mul_comm]

omit [Fintype Z] in
theorem distinguish {x y : Z × Z} (a : x ≠ y) (b : y ≠ x.swap) :
    ∃ i, color i y ≠ color i x := by
  by_contra! g
  obtain ⟨u,v⟩ := x
  obtain ⟨w,z⟩ := y
  have d : ∀ i, spot i u * spot i v = spot i w * spot i z := fun i => (g i).symm
  have k : ∀ i j : Z, spot i j ≠ 0 := by
    intro i j;unfold spot;split_ifs <;> simp
  have h : Complex.I ≠ 1 := by
    intro z
    have m := congrArg Complex.im z
    norm_num at m
  by_cases c : u=w
  · subst w
    have l : v ≠ z := fun r => a (by rw [r])
    exact h (by simpa [spot,l] using mul_left_cancel₀ (k v u) (d v))
  by_cases e : u=z
  · subst z
    have l : v ≠ w := fun r => b (by rw [r];rfl)
    have p := d v;rw [mul_comm _ (spot v u)] at p
    exact h (by simpa [spot,l] using mul_left_cancel₀ (k v u) p)
  by_cases l : u=v
  · have m : (-1:ℂ) = 1 := by simpa [spot,c,e,l.symm] using d u
    norm_num at m
  exact h (by simpa [spot,c,e,l] using d u)

omit [Fintype Z] in
theorem nontrivial {x y : Z} {p : Z → ℂ} (a : UnitPhases p) (e : p y ≠ p x) :
    p y * conj (p x) ≠ 1 := by
  intro g
  apply e
  have b := congrArg (· * p x) g
  dsimp only at b
  rwa [mul_assoc,mul_comm (conj (p x)),unit_cancel a,mul_one,one_mul] at b

theorem cleared (ρ : Mat Z) : Clears code ρ := by
  intro x y a b _ _
  obtain ⟨i,u⟩ := distinguish a b
  refine cancel (bump i) y x (nontrivial (tag_unit (unit_spot i)) u) fun k => ?_
  rw [next_color,next_color,map_mul,mul_mul_mul_comm,color]

end ClockNetwork.ExchangeRead
