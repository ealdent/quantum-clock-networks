import ModularTime.SignTree

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace


/-- Coefficient of z^i in the product of (1 + sign b * z).
Equivalently the signed sum over i-element subsets. -/
def coefficient : List Bool → ℕ → ℝ
  | _, 0 => 1
  | [], _+1 => 0
  | b::l, i+1 => coefficient l (i+1) + sign b * coefficient l i

theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

theorem coefficient_bound (l : List Bool) (i : ℕ) :
    |coefficient l i| ≤ (l.length.choose i : ℝ) := by
  induction l generalizing i with
  | nil => cases i <;> simp [coefficient]
  | cons b l h =>
    cases i with
    | zero => simp [coefficient]
    | succ i =>
      rw [coefficient,List.length_cons,Nat.choose_succ_succ,Nat.cast_add,add_comm (l.length.choose i : ℝ)]
      refine (abs_add_le _ _).trans (add_le_add (h _) ?_)
      rw [abs_mul,abs_sign,one_mul]
      exact h _

theorem uniform_sum {l : List Bool} {b : Bool} (u : ∀ a ∈ l, a = b) (i : ℕ) :
    coefficient l i = sign b ^ i * (l.length.choose i : ℝ) := by
  induction l generalizing i with
  | nil => cases i <;> simp [coefficient]
  | cons c l ih =>
    have h := ih (fun a ha => u a (List.mem_cons_of_mem _ ha))
    cases i with
    | zero => simp [coefficient]
    | succ i =>
      rw [coefficient,u c (by simp),h,h,List.length_cons,Nat.choose_succ_succ,Nat.cast_add,
        pow_succ]
      ring

theorem contrast {l : List Bool} {a b : Bool} (u : ∀ c ∈ l, c = b)
    (d : a ≠ b) (i : ℕ) (h : i < l.length) :
    |coefficient (a::l) (i+1)| < ((a::l).length.choose (i+1) : ℝ) := by
  have e : sign a = -sign b := by cases a <;> cases b <;> simp_all [sign]
  have s : 0 < (l.length.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h.le)
  have t : 0 < (l.length.choose (i+1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  rw [coefficient,e,uniform_sum u,uniform_sum u,List.length_cons,Nat.choose_succ_succ,Nat.cast_add]
  have p : sign b ^ (i+1) * (l.length.choose (i+1) : ℝ) +
      -sign b * (sign b ^ i * l.length.choose i) =
      sign b ^ (i+1) * ((l.length.choose (i+1) : ℝ) - l.length.choose i) := by
    rw [pow_succ]
    ring
  rw [p,abs_mul,abs_pow,abs_sign,one_pow,one_mul,abs_lt]
  constructor <;> linarith


end ModularTime.Horizon

