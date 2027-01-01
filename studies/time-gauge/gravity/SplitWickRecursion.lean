import SplitWickSlots

/-! # Wick recursion for a possibly nonsymmetric two-point function -/
noncomputable section
namespace ADM.SplitWick
variable {ι A : Type} [Ring A] [Algebra ℂ A]

/-- Delete one letter with coefficient d at that slot. -/
def contract (d : ι → ℂ) (f : List ι → A) (l : List ι) : A :=
  slots l (fun a r => d a • f r)

section
variable (d e : ι → ℂ) (f g : List ι → A) (l : List ι)

@[simp] theorem contract_nil : contract d f [] = 0 := rfl

@[simp] theorem contract_cons (a : ι) :
    contract d f (a::l) = d a • f l + contract d (fun r => f (a::r)) l := by
  simp only [contract,slots_cons]

theorem contract_append (m : List ι) :
    contract d f (l++m) = contract d (fun r => f (r++m)) l +
      contract d (fun s => f (l++s)) m := slots_append _ _ _

theorem contract_congr {f g : List ι → A} (h : ∀ a r, (a,r) ∈ cuts l → f r = g r) :
    contract d f l = contract d g l :=
  slots_congr _ fun a r hr => congrArg (fun z => d a • z) (h a r hr)

theorem contract_zero (h : ∀ a ∈ l, d a = 0) : contract d f l = 0 := by
  rw [contract,←slots_zero (A:=A) l]
  apply slots_congr
  intro a r hr
  rw [h a (cut_info hr).1,zero_smul]

theorem contract_add :
    contract d (fun r => f r + g r) l = contract d f l + contract d g l := by
  simp only [contract,smul_add,slots_add]

theorem contract_sub :
    contract d (fun r => f r - g r) l = contract d f l - contract d g l := by
  simp only [contract,smul_sub,slots_sub]

theorem contract_smul (c : ℂ) :
    contract d (fun r => c • f r) l = c • contract d f l := by
  unfold contract
  rw [←slots_smul]
  exact slots_congr _ fun _ _ _ => smul_comm _ _ _

theorem contract_mul_left (x : A) :
    contract d (fun r => x * f r) l = x * contract d f l := by
  simp only [contract,←mul_smul_comm,slots_mul_left]

theorem contract_mul_right (x : A) :
    contract d (fun r => f r * x) l = contract d f l * x := by
  simp only [contract,←smul_mul_assoc,slots_mul_right]

/-- The two deletions cannot hit the same slot. -/
theorem contract_comm :
    contract d (contract e f) l = contract e (contract d f) l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [contract_cons,contract_add,contract_smul]
    rw [ih]
    abel

theorem contract_cross (m : List ι) (h : List ι → List ι → A) :
    contract d (fun r => contract e (h r) m) l =
      contract e (fun s => contract d (fun r => h r s) l) m := by
  unfold contract
  simp only [←slots_smul]
  rw [slots_comm]
  apply slots_congr
  intro b s _
  exact slots_congr _ fun _ _ _ => smul_comm _ _ _

end

/-- The algebra may be an endomorphism algebra on a common invariant
domain. The only relation imposed on the fields is the central CCR. -/
structure Family (ι A : Type) [Ring A] [Algebra ℂ A] where
  φ : ι → A
  C : ι → ι → ℂ
  ccr : ∀ a b, φ a * φ b - φ b * φ a = (C a b - C b a) • (1:A)

namespace Family
variable (F : Family ι A)

private def raw : ℕ → List ι → A
  | _, [] => 1
  | 0, _::_ => 0
  | n+1, a::l => F.φ a * raw n l - contract (F.C a) (raw n) l

private theorem stable (n m : ℕ) (l : List ι) (hn : l.length ≤ n) (hm : l.length ≤ m) :
    F.raw n l = F.raw m l := by
  induction n generalizing m l with
  | zero =>
    cases l with
    | nil => simp [raw]
    | cons => simp at hn
  | succ n ih =>
    cases l with
    | nil => simp [raw]
    | cons a l =>
      cases m with
      | zero => simp at hm
      | succ m =>
        simp only [List.length_cons,Nat.succ_le_succ_iff] at hn hm
        rw [raw,raw,ih m l hn hm]
        congr 1
        apply contract_congr
        intro b r hr
        have ht := (cut_info hr).2.1.le
        exact ih _ _ (ht.trans hn) (ht.trans hm)

def W (l : List ι) := F.raw l.length l

@[simp] theorem W_nil : F.W [] = 1 := rfl

theorem W_cons (a : ι) (l : List ι) :
    F.W (a::l) = F.φ a * F.W l - contract (F.C a) F.W l := by
  unfold W
  rw [List.length_cons,raw]
  congr 1
  apply contract_congr
  exact fun _ _ hr => F.stable _ _ _ (cut_info hr).2.1.le le_rfl

@[simp] theorem W_one (a : ι) : F.W [a] = F.φ a := by simp [W_cons]

theorem W_two (a b : ι) : F.W [a,b] = F.φ a * F.φ b - F.C a b • (1:A) := by
  rw [W_cons]
  simp

theorem W_swap (a b : ι) (l : List ι) :
    F.W (a::b::l) = F.W (b::a::l) := by
  have h (x y : ι) : contract (F.C x) (fun r => F.W (y::r)) l =
      F.φ y * contract (F.C x) F.W l - contract (F.C x) (contract (F.C y) F.W) l := by
    simp only [W_cons,contract_sub,contract_mul_left]
  have he : F.φ a * F.φ b = F.φ b * F.φ a + (F.C a b - F.C b a) • (1:A) := by
    rw [←F.ccr]
    abel
  rw [W_cons,F.W_cons b (a::l),F.W_cons b l,F.W_cons a l,contract_cons,contract_cons,h,h,
    contract_comm (F.C a) (F.C b),mul_sub,mul_sub,←mul_assoc,←mul_assoc,he,
    add_mul,smul_mul_assoc,one_mul,sub_smul]
  abel

private theorem perm_length (n : ℕ) {l m : List ι} (h : l.Perm m) (hl : l.length ≤ n) :
    F.W l = F.W m := by
  induction n generalizing l m with
  | zero =>
    have h₁ : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    have h₂ : m = [] := List.length_eq_zero_iff.mp (h.length_eq.symm.trans
      (Nat.eq_zero_of_le_zero hl))
    rw [h₁,h₂]
  | succ n ih =>
    induction h with
    | nil => rfl
    | cons a h _ =>
      have ht := Nat.le_of_succ_le_succ hl
      rw [W_cons,W_cons,ih h ht,contract,contract]
      congr 1
      apply slots_perm h
      intro b r s hr hp
      rw [ih hp (hr.le.trans ht)]
    | swap => exact F.W_swap _ _ _
    | trans h _ ih₁ ih₂ =>
      exact (ih₁ hl).trans (ih₂ (by rw [←h.length_eq]; exact hl))

theorem W_perm {l m : List ι} (h : l.Perm m) : F.W l = F.W m :=
  F.perm_length l.length h le_rfl

end Family
#print axioms contract_nil
#print axioms contract_cons
#print axioms contract_append
#print axioms contract_congr
#print axioms contract_zero
#print axioms contract_add
#print axioms contract_sub
#print axioms contract_smul
#print axioms contract_mul_left
#print axioms contract_mul_right
#print axioms contract_comm
#print axioms contract_cross
#print axioms Family.W_nil
#print axioms Family.W_cons
#print axioms Family.W_one
#print axioms Family.W_two
#print axioms Family.W_swap
#print axioms Family.W_perm
end ADM.SplitWick
