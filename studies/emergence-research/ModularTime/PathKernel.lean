import ModularTime.FreshInner
import ModularTime.SignsRigid

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {i r n : ℕ} {l s : List (J × Bool)}

theorem mixed_formula (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (d : Trail A B r l) (e : Trail A B r s) (same : l.map Prod.fst = s.map Prod.fst)
    (hi : r ≤ i) :
    mixed A B l s i = coefficient (agreement l s) i := by
  induction d generalizing s i with
  | start =>
    cases e with
    | start =>
      cases i <;> simp [agreement,coefficient,mixed,raw,real_inner_self_eq_norm_sq,a0,b0]
    | step => simp at same
  | @step r l v prev up ih =>
    cases e with
    | start => simp at same
    | @step _ s z prior grow =>
      obtain ⟨a,b⟩ := v
      obtain ⟨a',c⟩ := z
      simp only [List.map_cons,List.cons.injEq] at same
      obtain ⟨rfl,eq⟩ := same
      cases i with
      | zero => simp [coefficient,mixed,raw_zero,real_inner_self_eq_norm_sq,a0,b0]
      | succ i =>
        rw [up.pascal grow b c hi,ih prior eq (by omega),ih prior eq (by omega),sign_product]
        rfl

theorem mixed_diagonal (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (d : Trail A B r l) (hi : r ≤ i) : mixed A B l l i = (l.length.choose i : ℝ) := by
  have a (v : List (J × Bool)) : ∀ c ∈ agreement v v, c = true := by
    induction v with
    | nil => simp [agreement]
    | cons x v h =>
      simp only [agreement,List.zipWith_cons_cons,beq_self_eq_true] at h ⊢
      exact fun c hc => (List.mem_cons.mp hc).elim id (h c)
  rw [mixed_formula a0 b0 d d rfl hi,uniform_sum (a l),agreement_length rfl]
  simp [sign]


end ModularTime.Horizon

