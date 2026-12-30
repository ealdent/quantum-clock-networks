import ModularTime.EndLongest

noncomputable section
namespace ModularTime.Endpoints
open Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A B R : Op H}

variable {I K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def op (P : I → Op H) : List I → H → H
 | [],x => x
 | i::l,x => P i (op P l x)

def moment (P : I → Op H) (x : H) (l : List I) := (⟪x,op P l x⟫_ℂ).re

def projs (P : I → Op H) (i : I) := yes (P i)

theorem append (P : I → Op H) (l m : List I) (x : H) :
    op P (l++m) x = op P l (op P m x) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,op,ih,op]

theorem mirror {P : I → Op H} (sym : ∀ i x y, ⟪P i x,y⟫_ℂ = ⟪x,P i y⟫_ℂ)
    (l : List I) (x y : H) :
    ⟪op P l x,y⟫_ℂ = ⟪x,op P l.reverse y⟫_ℂ := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    rw [op,sym,ih,List.reverse_cons,append,op,op]

theorem branch_norm {P : I → Op H} (p : ∀ i, Bit (P i))
    (a : I) (l : List I) (x : H) :
    ‖op (projs P) (a::l) x‖^2=moment (projs P) x (l.reverse++a::l) := by
  rw [moment,append,← mirror (P:=projs P) (fun i => (p i).flip)]
  simp only [op,projs,(p a).square,Complex.ofReal_re]

theorem expand_at (P : I → Op H) (x : H) (m : List I) (a : I) (l : List I) :
    (⟪x,op P m (op (projs P) (a::l) x)⟫_ℂ).re =
     ((⟪x,op P m (op (projs P) l x)⟫_ℂ).re +
      (⟪x,op P (m++[a]) (op (projs P) l x)⟫_ℂ).re)/2 := by
  have lin : ∀ v w : H, op P m ((1/2:ℂ) • (v+w)) =
        (1/2:ℂ) • (op P m v+op P m w) := by
    intro v w
    induction m with
    | nil => rfl
    | cons i m ih => rw [op,ih,map_smul,map_add,op,op]
  rw [op.eq_2 (projs P),projs,yes_apply,lin,append,op,op,
    inner_smul_right,inner_add_right]
  norm_num
  ring

variable {P : I → Op H} {Q : I → Op K} {x : H} {y : K} {n : ℕ}

theorem replace (same : ∀ s, List.length s ≤ n → moment P x s = moment Q y s)
    (m l : List I) (bound : m.length+l.length ≤ n) :
    (⟪x,op P m (op (projs P) l x)⟫_ℂ).re =
    (⟪y,op Q m (op (projs Q) l y)⟫_ℂ).re := by
  induction l generalizing m with
  | nil => exact same m (by simpa using bound)
  | cons a l ih =>
    rw [expand_at,expand_at,ih m (by simp at bound; omega),
      ih (m++[a]) (by simp at bound ⊢; omega)]

/-- Every yes/no record uses real moments through twice its length minus
one. Use signed labels so that complementary answers are included. -/
theorem records (p : ∀ i, Bit (P i)) (q : ∀ i, Bit (Q i))
    (same : ∀ s, List.length s ≤ n → moment P x s = moment Q y s)
    (l : List I) (bound : 2*l.length ≤ n+1) :
    ‖op (projs P) l x‖^2 = ‖op (projs Q) l y‖^2 := by
  cases l with
  | nil =>
    have h := same [] (Nat.zero_le _)
    simpa only [moment,op,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow,Complex.ofReal_re] using h
  | cons a l =>
    rw [branch_norm p,branch_norm q]
    exact replace same [] _ (by simp at bound ⊢; omega)

end ModularTime.Endpoints

