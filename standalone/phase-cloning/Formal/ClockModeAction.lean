import Formal.ClockModeBasis

/-!
Apply the original unshifted operator on product words. In legal
coordinates only the blank row sees the cyclic second difference.
The proof also computes the action off the legal support.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

def H (u : Wave n q) := Wall.H (rule n) u
def cycle (v : Wall.Index n q → ℂ) (i : Wall.Index n q) := (v i-v (i-1)) + (v i-v (i+1))
def localPart (f : Point n q → ℂ) (i : Wall.Index n q) (a : Shape n) :=
  ∑ b, if move a b then f (i,a)-f (i,b) else 0
def slidePart (f : Point n q → ℂ) (i : Wall.Index n q) (a : Shape n) :=
  if a = start n then cycle (fun j => f (j,a)) i else 0

variable (f : Point n q → ℂ)

theorem second_diff (w : Wall.Index n q → ℂ) (i : Wall.Index n q) :
    (∑ j, if Wall.adjacent i j then w i-w j else 0) = cycle w i := by
  have k (j) : (if Wall.adjacent i j then w i-w j else 0) =
      (if j = i-1 then w i-w j else 0) + (if j = i+1 then w i-w j else 0) := by
    by_cases a : j = i-1
    · subst j; simp [Wall.adjacent,Wall.separated i]
    simp [Wall.adjacent,a]
  simp only [k,sum_add_distrib,sum_ite_eq',mem_univ,if_true,cycle]

theorem raw {B : Type} [Fintype B] (g : Policy (graph n) B)
    (u : Wall.Space n q B → ℂ) (x : Wall.Space n q B) : ∀ I : Fintype (Wall.Space n q B),
    Wall.H g u x = Wall.price g x * u x + ∑ y ∈ @univ _ I,
      if Wall.Bond g x y then u x - u y else 0 := by
  let std : Fintype (Wall.Space n q B) := inferInstance
  intro I
  have e := Subsingleton.elim I std
  subst I
  rfl

theorem explicit (u : Wave n q) (x : Basis n q) :
    H u x = Wall.price (rule n) x * u x + ∑ y, if Wall.Bond (rule n) x y then u x - u y else 0 :=
  raw (rule n) u x (inferInstance : Fintype (Basis n q))

variable (e : (n:ZMod q) ≠ 0)
include e
theorem vanishing {z : Basis n q} (p : ¬Wall.Legal (rule n) z) : H (pack f) z = 0 := by
  rw [explicit,outside e _ p,mul_zero,zero_add]
  refine sum_eq_zero fun i _ => ?_
  split
  next h => rw [outside e _ (fun k => p (h.symm.preserves k)),sub_zero]
  rfl

omit [NeZero q] in
theorem separated (i j : Wall.Index n q) (a b : Shape n) :
    (if Wall.Bond (rule n) (coordinate (i,a)) (coordinate (j,b)) then
      pack f (coordinate (i,a)) - pack f (coordinate (j,b)) else 0) =
    (if j = i then if move a b then f (i,a) - f (i,b) else 0 else 0) +
    (if b = a then if a = start n then
      if Wall.adjacent i j then f (i,a) - f (j,a) else 0 else 0 else 0) := by
  simp only [moves e,locate_value e]
  by_cases k : j = i
  · subst j; simp [Wall.no_loop]
  by_cases d : b = a
  · subst b; by_cases h : a = start n <;> simp [h,k,Ne.symm k]
  have m : ¬ (a = start n ∧ b = start n) := fun ⟨p,q⟩ => d (q.trans p.symm)
  simp [d,k,Ne.symm k,m]

theorem operate (i : Wall.Index n q) (a : Shape n) :
    H (pack f) (coordinate (i,a)) = f (i,a) + (localPart f i a + slidePart f i a) := by
  have h := permitted e (i,a)
  have b := (Wall.exact_min (rule n) e _).mpr h
  rw [Wall.offset,sub_eq_zero] at b
  rw [explicit,b,Complex.ofReal_one,one_mul]
  rw [sum_legal e]
  · simp only [separated f e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    rw [locate_value e]
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,if_true,localPart]
    unfold slidePart
    by_cases v : a = start n
    · simp only [if_pos v]
      exact congrArg (f (i,a)+·) (congrArg (localPart f i a+·)
        (second_diff (fun j => f (j,a)) i))
    simp [v]
  intro x k
  exact if_neg (fun m => k (m.preserves h))

end ClockNetwork.Resonance
