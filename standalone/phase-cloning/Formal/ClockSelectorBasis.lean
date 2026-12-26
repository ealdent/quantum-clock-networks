import Formal.ClockSelectorSupport

/-!
Each cell has two designated, orthogonal modes. The whole
string family is orthonormal. The single-coordinate rules have
an explicit action on all strings, including the forbidden ones.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

abbrev ArraySpace (m : ℕ) (Y : Type) := Fin m → Y

omit [Fintype Y] in
theorem replace (v : Fin m → Y → ℂ) (i : Fin m) (x : ArraySpace m Y) (z : Y → ℂ) :
    tensor (Function.update v i z) x =
    (∏ j ∈ univ.erase i, v j (x j))*z (x i) := by
  rw [tensor,← prod_erase_mul _ _ (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl fun j h => by rw [Function.update_of_ne (mem_erase.mp h).1]

omit [Fintype Y] in
theorem at_coordinate (v : Fin m → Y → ℂ) (i : Fin m) (F : Operator Y) :
    onSite F i (tensor v) = tensor (Function.update v i (F (v i))) := by
  funext x
  rw [replace]
  let a := ∏ j ∈ univ.erase i, v j (x j)
  change F (fun z => tensor v (Function.update x i z)) (x i) = _
  rw [show (fun z => tensor v (Function.update x i z)) = a • v i from
    funext (factor v i x),map_smul]
  rfl

variable (C : Family Bool Y)

def string (a : Bits m) := tensor fun i => C.vec (a i)
def basis (m : ℕ) : Family (Bits m) (ArraySpace m Y) where
  vec a := string C a
  orth a b := by
    rw [string,string,tensor_dot]
    by_cases h : a = b
    · simp [C.orth,h]
    rw [if_neg h]
    obtain ⟨i,p⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by rw [C.orth,if_neg p])

theorem string_dot (a b : Bits m) :
    dot (string C a) (string C b) = if a = b then 1 else 0 :=
  (basis C m).orth a b

variable (i : Fin m) (a : Bits m)

theorem accepted : onSite (accept C) i (string C a) = string C a := by
  rw [string,at_coordinate,accept_vec,Function.update_eq_self]

theorem at_bit (b : Bool) :
    onSite (bit C b) i (string C a) = if a i = b then string C a else 0 := by
  rw [string,at_coordinate,bit_vec]
  split
  · rw [Function.update_eq_self]
  funext x
  rw [replace]; simp

theorem at_switch :
    onSite (difference C) i (string C a) = string C a - string C (toggle i a) := by
  rw [string,at_coordinate,difference_vec,string]
  have k : (fun j => C.vec (toggle i a j)) =
      Function.update (fun j => C.vec (a j)) i (C.vec (!a i)) := by
    funext j
    by_cases h : j = i
    · subst j; simp [toggle]
    simp [h,toggle]
  funext x
  rw [k,replace,Pi.sub_apply,Pi.sub_apply,replace,mul_sub]
  have eq : tensor (fun j => C.vec (a j)) x =
      (∏ j ∈ univ.erase i, C.vec (a j) (x j)) * C.vec (a i) (x i) :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  rw [eq]

end ClockNetwork.Selection
