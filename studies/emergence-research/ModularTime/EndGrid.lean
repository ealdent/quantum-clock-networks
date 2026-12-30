import ModularTime.EndTwo
import Mathlib.RingTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ModularTime.Endpoints
open Real MeasureTheory Filter

theorem irrational_product : Irrational (√17*√19) := by
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 17),show (17:ℝ)*19=323 by norm_num]
  apply irrational_sqrt_ofNat_iff.mpr
  rintro ⟨m,h⟩
  by_cases k : m ≤ 17
  · have t := Nat.mul_le_mul k k
    omega
  · have t := Nat.mul_le_mul (show 18 ≤ m by omega) (show 18 ≤ m by omega)
    omega

theorem grid_cross {a b k l : ℤ} {x : ℝ}
    (A : x=a+2*k*√17) (B : x=b+2*l*√19) : x=a ∨ x=b := by
  by_cases u : k=0
  · exact Or.inl (by simpa [u] using A)
  by_cases v : l=0
  · exact Or.inr (by simpa [v] using B)
  have h : ((a:ℝ)-b)^2=(2*l*√19-2*k*√17)^2 := by congr 1; linarith
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have t := Real.sq_sqrt (show (0:ℝ) ≤ 19 by norm_num)
  exfalso
  apply irrational_product.ne_rational (4*l^2*19+4*k^2*17-(a-b)^2) (8*l*k)
  rw [eq_div_iff (by exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num : (8:ℤ) ≠ 0) v) u)]
  push_cast
  linear_combination h + 4*(k:ℝ)^2*s + 4*(l:ℝ)^2*t

theorem lattice {d x : ℝ} (hd : d ≠ 0) {n : ℤ}
    (h : cos ((π/d)*x)=cos ((π/d)*n)) :
    ∃ a k : ℤ, (a=n ∨ a= -n) ∧ x=a+2*k*d := by
  obtain ⟨k,u|u⟩ := Real.cos_eq_cos_iff.mp h
  · refine ⟨n,-k,Or.inl rfl,?_⟩
    rw [Int.cast_neg]
    field_simp at u
    linarith
  · refine ⟨-n,k,Or.inr rfl,?_⟩
    rw [Int.cast_neg]
    field_simp at u
    linarith

theorem no_alias {x : ℝ} {m n : ℤ}
    (a : cos ((π/√17)*x)=cos ((π/√17)*m))
    (b : cos ((π/√19)*x)=cos ((π/√19)*n)) :
    (x=m ∨ x= -(m:ℝ)) ∨ (x=n ∨ x= -(n:ℝ)) := by
  obtain ⟨i,k,r,u⟩ := lattice (by positivity) a
  obtain ⟨j,l,s,v⟩ := lattice (by positivity) b
  rcases grid_cross u v with w|w
  · left
    rcases r with r|r <;> simp [w,r]
  · right
    rcases s with s|s <;> simp [w,s]

end ModularTime.Endpoints

