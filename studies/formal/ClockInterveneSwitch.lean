import Formal.ClockInterveneScreen

/-! Each local query mixes only two equal-energy alternatives.
Both answers are retained, including a fair bit on the complement. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

open scoped Classical
variable {X : Type}

def blade (a b : X) : Table X := fun i j => if i = a ∧ j = b then 1 else 0
def spin (z : ℂ) (a b : X) : Table X := fun i j =>
  z * blade a b i j + conj z * blade b a i j
def button (z : ℂ) (a b : X) (r : Bool) : Table X := fun i j =>
  (diagOne i j + sgn r * spin z a b i j)/2

def foldIn (a b x : X) := if x = a then b else x
def factor (z : ℂ) (a : X) (r : Bool) (x : X) := if x = a then sgn r * z else 1

theorem local_factor {z : ℂ} (n : z * conj z = 1) {a b : X} (d : a ≠ b)
    (r : Bool) (x y : X) :
    (if foldIn a b x = foldIn a b y then factor z a r x * conj (factor z a r y) else 0) =
    diagOne x y + sgn r * spin z a b x y := by
  have s : conj (sgn r) = sgn r := by cases r <;> simp [sgn]
  have u : sgn r * sgn r = 1 := by cases r <;> simp [sgn]
  by_cases e : x = a
  · subst x
    by_cases f : y = a
    · subst y
      simp [foldIn,factor,diagOne,spin,blade,d,s,mul_mul_mul_comm (sgn r) z,u,n]
    by_cases k : y = b <;> simp [foldIn,factor,diagOne,spin,blade,d,Ne.symm d,
      f,Ne.symm f,k,eq_comm (a := b)]
  by_cases f : y = a
  · subst y
    by_cases k : x = b <;> simp [foldIn,factor,diagOne,spin,blade,d,Ne.symm d,e,k,s]
  simp [foldIn,factor,diagOne,spin,blade,e,f]

theorem button_pos [Fintype X] {z : ℂ} (n : z * conj z = 1) {a b : X} (d : a ≠ b)
    (r : Bool) : Positive (button z a b r) := by
  refine ⟨X,inferInstance,fun x k =>
    if k = foldIn a b x then scale * factor z a r x else 0,?_⟩
  intro x y
  rw [button,← local_factor n d]
  rw [sum_eq_single (foldIn a b x)]
  · by_cases e : foldIn a b x = foldIn a b y
    · simp only [if_true,if_pos e,map_mul,scale_real,mul_mul_mul_comm scale,scale_sq]
      ring
    simp [e]
  · intro k _ h
    simp [h]
  · simp

theorem button_complete (z : ℂ) (a b : X) (i j : X) :
    button z a b false i j + button z a b true i j = diagOne i j := by
  simp [button,sgn]
  ring

theorem button_fixed {H : X → ℝ} {a b : X} (f : H a = H b) (z : ℂ) (r : Bool) :
    Invariant H (button z a b r) := by
  intro x y e
  have k : x ≠ y := fun g => e (congrArg H g)
  have m : ¬ (x = a ∧ y = b) := by rintro ⟨rfl,rfl⟩; exact e f
  have l : ¬ (x = b ∧ y = a) := by rintro ⟨rfl,rfl⟩; exact e f.symm
  simp only [button,diagOne,spin,blade,if_neg k,if_neg m,if_neg l]
  ring

end ClockNetwork.Intervene.Carrier
