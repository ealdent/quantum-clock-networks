import SplitWickRecursion

/-! # Exact operator product as a sum over partial matchings

The recursion processes each slot on the left exactly once. A slot can
remain free or be paired with any one still available slot on the right.
-/
noncomputable section
namespace ADM.SplitWick.Family
variable {ι A : Type} [Ring A] [Algebra ℂ A] (F : Family ι A)
set_option maxHeartbeats 500000

/-- l is still to be processed, p contains the left slots kept so far,
and m contains the right slots still available. -/
def expand (D : ι → ι → ℂ) : List ι → List ι → List ι → A
  | [], p, m => F.W (p++m)
  | a::l, p, m => expand D l (a::p) m + contract (D a) (expand D l p) m

variable (D : ι → ι → ℂ)

theorem expand_perm (l : List ι) {p q : List ι} (hp : p.Perm q) (m : List ι) :
    F.expand D l p m = F.expand D l q m := by
  induction l generalizing p q m with
  | nil => exact F.W_perm (hp.append_right m)
  | cons a l ih =>
    rw [expand,expand,ih (hp.cons a)]
    congr 1
    exact contract_congr _ _ fun _ _ _ => ih hp _

theorem expand_right (l p m : List ι) (b : ι) :
    F.expand D l p (b::m) = F.expand D l (b::p) m +
      contract (fun a => D a b) (fun r => F.expand D r p m) l := by
  induction l generalizing p m with
  | nil =>
    rw [expand,expand,contract_nil,add_zero]
    exact F.W_perm (List.perm_middle)
  | cons a l ih =>
    rw [expand,ih,contract_cons,expand,contract_cons]
    simp only [ih,expand,contract_add]
    rw [F.expand_perm D l (List.Perm.swap a b p)]
    rw [contract_cross (D a) (fun x => D x b) m l
      (fun s r => F.expand D r p s)]
    abel

theorem expand_flip (l p m : List ι) :
    F.expand D l p m = F.expand (flip D) m p l := by
  induction l generalizing p m with
  | nil =>
    induction m generalizing p with
    | nil => rfl
    | cons b m ih =>
      rw [F.expand_right D [] p m b,contract_nil,add_zero,ih,expand,
        contract_nil,add_zero]
  | cons a l ih =>
    rw [expand,F.expand_right (flip D) m p l a,ih]
    congr 1
    exact contract_congr _ _ fun _ _ _ => ih _ _

/-- A new field is either free, paired with the right, or paired with
a still unpaired left letter. This last contribution cancels the
subtraction in the Wick recursion. -/
theorem insert_field (a : ι) (l p m : List ι) :
    F.φ a * F.expand F.C l p m =
      F.expand F.C (a::l) p m +
      contract (F.C a) (fun r => F.expand F.C l r m) p +
      contract (F.C a) (fun r => F.expand F.C r p m) l := by
  induction l generalizing p m with
  | nil =>
    simp only [expand,contract_nil,add_zero,List.cons_append,W_cons,contract_append]
    abel
  | cons b l ih =>
    rw [expand,mul_add,ih,←contract_mul_left]
    simp only [ih,expand,contract_add,contract_cons]
    rw [F.expand_perm F.C l (List.Perm.swap b a p)]
    rw [contract_comm (F.C b) (F.C a)]
    rw [contract_cross (F.C b) (F.C a) m p
      (fun s r => F.expand F.C l r s)]
    rw [contract_cross (F.C b) (F.C a) m l
      (fun s r => F.expand F.C r p s)]
    abel

private theorem product_length (n : ℕ) (l m : List ι) (hn : l.length ≤ n) :
    F.W l * F.W m = F.expand F.C l [] m := by
  induction n generalizing l with
  | zero =>
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simp [he,expand]
  | succ n ih =>
    cases l with
    | nil => simp [expand]
    | cons a l =>
      have ht := Nat.le_of_succ_le_succ hn
      have he : contract (F.C a) F.W l * F.W m =
          contract (F.C a) (fun r => F.expand F.C r [] m) l := by
        rw [←contract_mul_right]
        exact contract_congr _ _ fun _ _ hr => ih _ ((cut_info hr).2.1.le.trans ht)
      rw [W_cons,sub_mul,mul_assoc,ih l ht,he,insert_field,contract_nil,add_zero,
        add_sub_cancel_right]

theorem product (l m : List ι) : F.W l * F.W m = F.expand F.C l [] m :=
  F.product_length l.length l m le_rfl

theorem commutator (l m : List ι) :
    F.W l * F.W m - F.W m * F.W l =
      F.expand F.C l [] m - F.expand (flip F.C) l [] m := by
  rw [F.product l m,F.product m l,F.expand_flip F.C m [] l]

#print axioms expand_perm
#print axioms expand_right
#print axioms expand_flip
#print axioms insert_field
#print axioms product
#print axioms commutator
end ADM.SplitWick.Family
