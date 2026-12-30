import ModularTime.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

noncomputable section
namespace ModularTime.Fifth

variable {A : Type*} [Ring A] (τ : A →+ ℝ) (a b : A)
  (x : a*a = 1) (y : b*b = 1) (u : τ a = 0) (v : τ b = 0)
  (p : τ (a*(b*a)) = 0) (q : τ (b*(a*b)) = 0)

def alternating (a b : A) := a*(b*(a*(b*a)))
def branch (a b : A) := (1+a)*(1+b)*(1+a)*(1+b)*(1+a)

theorem left (x y : A) : ((2:ℕ) • x)*y = (2:ℕ) • (x*y) := by simp only [nsmul_eq_mul,mul_assoc]
theorem right (x y : A) : x*((2:ℕ) • y) = (2:ℕ) • (x*y) := by simp only [nsmul_eq_mul,Nat.cast_ofNat,two_mul,mul_add]

include x y u v in
theorem thirds (e : τ ((a+(2:ℕ) • b)^3) = 0) (f : τ ((b+(2:ℕ) • a)^3) = 0) :
    τ (a*(b*a)) = 0 ∧ τ (b*(a*b)) = 0 := by
  simp only [pow_succ,pow_zero,one_mul,mul_one,add_mul,mul_add,left,right,
    mul_assoc,x,y,map_add,map_nsmul,u,v] at e f
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at e f
  constructor <;> linarith

include x y u v p q in
theorem fifth :
    τ ((a+(2:ℕ) • b)^5) = 4 * τ (alternating a b) + 8 * τ (alternating b a) := by
  simp only [alternating,pow_succ,pow_zero,one_mul,mul_one,add_mul,mul_add,left,right,
    mul_assoc,x,y,map_add,map_nsmul,u,v,p,q]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  ring

include x y u v p q in
theorem ordered :
    τ (branch a b) - τ (branch (-a) (-b)) = 2 * τ (alternating a b) := by
  simp only [branch,alternating,add_mul,mul_add,neg_mul,mul_neg,one_mul,mul_one,
    mul_assoc,x,y,map_add,map_neg,u,v,p,q]
  ring

include x y u v in
theorem test (e : τ ((a+(2:ℕ) • b)^3) = 0) (f : τ ((b+(2:ℕ) • a)^3) = 0)
    (z : τ (alternating b a) = -τ (alternating a b))
    (k : τ (alternating a b) < -0.303977) :
    1.215908 < τ ((a+(2:ℕ) • b)^5) ∧
      (τ (branch a b) - τ (branch (-a) (-b)))/32 < -0.018998 := by
  obtain ⟨p,q⟩ := thirds τ a b x y u v e f
  rw [fifth τ a b x y u v p q,ordered τ a b x y u v p q,z]
  constructor <;> linarith

end ModularTime.Fifth

