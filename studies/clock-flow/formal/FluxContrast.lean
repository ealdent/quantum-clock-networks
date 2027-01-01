import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! A test using three central outcomes and two settings at each.
For each sign we subtract outcomes from different settings. -/
noncomputable section
namespace ClockFlow.Flux
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

abbrev Response (M : Type*) [AddCommGroup M] [Module ℝ M] := M →ₗ[ℝ] M →ₗ[ℝ] ℝ

def net (p : M → ℝ) (T : Response M) (P Q : M) :=
  p P * T P Q - p Q * T Q P

def around (T : Response M) (P Q R : M) :=
  T P Q - T P R + (T Q R - T Q P) + (T R P - T R Q)

def load (r d : ℝ) (s : Bool) := if s then r + d else r - d

structure Test (p : M → ℝ) (F : M → M → ℝ) (r d a j : ℝ)
    (P Q R : M) (X Y : Bool → M) : Prop where
  center : p P = r
  left : ∀ s, p (X s) = load r d s
  right : ∀ s, p (Y s) = load r d s
  compare : ∀ s, X s - Y s = a • (Q - R)
  up : ∀ s, F P (X s) = a*j
  down : ∀ s, F P (Y s) = -(a*j)

def Fits (D F : M → M → ℝ) (ε : ℝ) (P : M) (X Y : Bool → M) :=
  ∀ s, |D P (X s) - F P (X s)| ≤ ε ∧ |D P (Y s) - F P (Y s)| ≤ ε

variable {p : M → ℝ} {T : Response M} {F : M → M → ℝ}
  {P Q R : M} {X Y U V W Z : Bool → M} {r d a j ε : ℝ}

theorem subtract (h : Test p F r d a j P Q R X Y)
    (k : Fits (net p T) F ε P X Y) (s : Bool) :
    |a*(r*(T P Q - T P R) - load r d s*(T Q P - T R P)) - 2*a*j| ≤ 2*ε := by
  obtain ⟨l,b⟩ := k s
  rw [h.up] at l
  rw [h.down] at b
  have t := (abs_sub _ _).trans (add_le_add l b)
  have u := congrArg (T P) (h.compare s)
  have v := congrArg (fun C => T C P) (h.compare s)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at u v
  unfold net at t
  rw [h.center,h.left,h.right] at t
  rw [two_mul ε]
  refine le_trans (le_of_eq (congrArg abs ?_)) t
  linear_combination -r * u + load r d s * v

theorem collect (h : Test p F r d a j P Q R X Y)
    (k : Test p F r d a j Q R P U V) (l : Test p F r d a j R P Q W Z)
    (b : Fits (net p T) F ε P X Y) (c : Fits (net p T) F ε Q U V)
    (f : Fits (net p T) F ε R W Z) (s : Bool) :
    |(r + load r d s) * (a * around T P Q R) - 6*a*j| ≤ 6*ε := by
  have x := abs_le.mp (subtract h b s)
  have y := abs_le.mp (subtract k c s)
  have z := abs_le.mp (subtract l f s)
  unfold around
  apply abs_le.mpr
  constructor <;> linarith only [x.1,x.2,y.1,y.2,z.1,z.2]

theorem eliminate {C : ℝ} (u : 0 ≤ 2*r+d) (v : 0 ≤ 2*r-d)
    (x : |(2*r+d)*C-6*a*j| ≤ 6*ε) (y : |(2*r-d)*C-6*a*j| ≤ 6*ε) :
    |a*d*j| ≤ 2*r*ε := by
  have hh := (abs_sub _ _).trans (add_le_add
    (show |(2*r-d)*((2*r+d)*C-6*a*j)| ≤ (2*r-d)*(6*ε) from by
      rw [abs_mul,abs_of_nonneg v]; exact mul_le_mul_of_nonneg_left x v)
    (show |(2*r+d)*((2*r-d)*C-6*a*j)| ≤ (2*r+d)*(6*ε) from by
      rw [abs_mul,abs_of_nonneg u]; exact mul_le_mul_of_nonneg_left y u))
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1,hh.2]

theorem six (h : Test p F r d a j P Q R X Y)
    (k : Test p F r d a j Q R P U V) (l : Test p F r d a j R P Q W Z)
    (b : Fits (net p T) F ε P X Y) (c : Fits (net p T) F ε Q U V)
    (f : Fits (net p T) F ε R W Z) (u : 0 ≤ 2*r+d) (v : 0 ≤ 2*r-d) :
    |a*d*j| ≤ 2*r*ε := by
  have t := collect h k l b c f
  apply eliminate (C := a * around T P Q R) u v
  · simpa only [load,if_true,← add_assoc,← two_mul] using t true
  · simpa only [load,Bool.false_eq_true,if_false,← add_sub_assoc,← two_mul] using t false

end ClockFlow.Flux
