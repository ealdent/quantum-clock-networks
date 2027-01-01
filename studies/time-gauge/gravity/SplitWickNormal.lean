import SplitWickPolynomial

/-! # Agreement with normal ordering by raising and lowering

This algebraic step also works for arbitrary sums of creation and
annihilation modes. No inner product is needed for the identity.
-/
noncomputable section
namespace ADM.SplitWick
variable {ι A : Type} [Ring A] [Algebra ℂ A]

structure Split (F : Family ι A) where
  up : ι → A
  down : ι → A
  field : ∀ a, F.φ a = up a + down a
  cross : ∀ a b, down a * up b = up b * down a + F.C a b • (1:A)
  commute : ∀ a b, down a * down b = down b * down a

namespace Split
variable {F : Family ι A} (S : Split F)

def order : List ι → A
  | [] => 1
  | a::l => S.up a * order l + order l * S.down a

theorem move (a : ι) (l : List ι) :
    S.down a * S.order l = S.order l * S.down a + contract (F.C a) S.order l := by
  induction l with
  | nil => simp [order]
  | cons b l ih =>
    rw [order,mul_add,←mul_assoc,S.cross,add_mul,mul_assoc,ih,
      ←mul_assoc (S.down a) (S.order l),ih,contract_cons]
    simp only [order,contract_add,contract_mul_left,contract_mul_right,smul_mul_assoc,
      one_mul,add_mul,mul_add,mul_assoc]
    rw [S.commute a b]
    abel

private theorem equals_length (n : ℕ) (l : List ι) (hl : l.length ≤ n) :
    F.W l = S.order l := by
  induction n generalizing l with
  | zero =>
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simp [he,order]
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      have ht := Nat.le_of_succ_le_succ hl
      have he : contract (F.C a) F.W l = contract (F.C a) S.order l :=
        contract_congr _ _ fun _ _ hr => ih _ ((cut_info hr).2.1.le.trans ht)
      rw [Family.W_cons,ih l ht,he,S.field,add_mul,S.move,order]
      abel

theorem wick (l : List ι) : F.W l = S.order l := S.equals_length l.length l le_rfl

theorem wick_head (a : ι) (l : List ι) :
    F.W (a::l) = S.up a * F.W l + F.W l * S.down a := by
  rw [S.wick,S.wick,order]

end Split

namespace Grid
open MvPolynomial
variable {α κ : Type} (s : ℝ)

def raise (a : Label α κ) : Op α κ :=
  raiseCoeff s a • (LinearMap.mul ℂ (Poly α κ) (X (mode a)))

def lower (a : Label α κ) : Op α κ :=
  lowerCoeff s a • (pderiv (mode a)).toLinearMap

theorem raise_apply (a : Label α κ) (f : Poly α κ) :
    raise s a f = raiseCoeff s a • (X (mode a) * f) := rfl

theorem lower_apply (a : Label α κ) (f : Poly α κ) :
    lower s a f = lowerCoeff s a • pderiv (mode a) f := rfl

variable [DecidableEq α] [DecidableEq κ]

def split (α κ : Type) [DecidableEq α] [DecidableEq κ] (s : ℝ) : Split (family α κ s) where
  up := raise s
  down := lower s
  field a := by
    apply LinearMap.ext
    intro f
    rw [family_φ,field_apply,LinearMap.add_apply,raise_apply,lower_apply,add_comm]
  cross a b := by
    apply LinearMap.ext
    intro f
    rw [Module.End.mul_apply,LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,
      Module.End.one_apply,lower_apply,raise_apply,lower_apply,raise_apply,
      Derivation.map_smul,pderiv_mul,mul_smul_comm,family_C,C_factor]
    by_cases h : mode a = mode b
    · rw [if_pos h,h,pderiv_X_self,one_mul]
      module
    rw [if_neg h,pderiv_X_of_ne (Ne.symm h),zero_mul]
    module
  commute a b := by
    apply LinearMap.ext
    intro f
    simp only [Module.End.mul_apply,lower_apply,Derivation.map_smul]
    rw [partial_comm (mode a) (mode b),smul_comm]

theorem apply_cons (a : Label α κ) (l : List (Label α κ)) (f : Poly α κ) :
    (family α κ s).W (a::l) f =
      raiseCoeff s a • (X (mode a) * (family α κ s).W l f) +
      lowerCoeff s a • (family α κ s).W l (pderiv (mode a) f) := by
  rw [(split α κ s).wick_head,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply]
  change raise s a _ + (family α κ s).W l (lower s a f) = _
  rw [raise_apply,lower_apply,map_smul]

theorem vacuum (l : List (Label α κ)) :
    (family α κ s).W l 1 =
      (l.map (fun a => raiseCoeff s a • (X (mode a) : Poly α κ))).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [apply_cons,pderiv_one,map_zero,smul_zero,add_zero,ih,List.map_cons,
      List.prod_cons,smul_mul_assoc]

end Grid

#print axioms Split.move
#print axioms Split.wick
#print axioms Split.wick_head
#print axioms Grid.raise_apply
#print axioms Grid.lower_apply
#print axioms Grid.apply_cons
#print axioms Grid.vacuum
end ADM.SplitWick
