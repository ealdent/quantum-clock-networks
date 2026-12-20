import Formal.ClockSparseCycleResult

/-!
Two graphs on four ports allow at most one nontrivial inverse pair. This finite check enumerates possible images of the labels, without a native evaluator.
-/
noncomputable section
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}


def turn : Equiv.Perm (Fin 4) where
  toFun := ![2,0,1,3]
  invFun := ![1,2,0,3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def cross : Equiv.Perm (Fin 4) where
  toFun := ![2,3,1,0]
  invFun := ![3,2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem cubic : turn*turn*turn=1 := by apply Equiv.ext; intro i; fin_cases i <;> rfl
theorem quartic : cross*cross*cross*cross=1 := by apply Equiv.ext; intro i; fin_cases i <;> rfl

theorem different : turn ≠ turn⁻¹ ∧ cross ≠ cross⁻¹ := by
  constructor <;> intro h
  · exact (by decide : (2:Fin 4) ≠ 1) (DFunLike.congr_fun h 0)
  · exact (by decide : (2:Fin 4) ≠ 3) (DFunLike.congr_fun h 0)

set_option synthInstance.maxSize 4096 in
theorem table : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (![a,b,c,d] a = 0 ∧ ![a,b,c,d] b = 1 ∧ ![a,b,c,d] c = 2 ∧ ![a,b,c,d] d = 3) ∨
    ((a ≠ 3 → b ≠ 3 → d ≠ 0 → d ≠ 1 →
      (a=2 ∧ b=0 ∧ c=1 ∧ d=3) ∨ (a=1 ∧ b=2 ∧ c=0 ∧ d=3)) ∧
     (a ≠ 1 → b ≠ 0 → c ≠ 3 → d ≠ 2 →
      (a=2 ∧ b=3 ∧ c=1 ∧ d=0) ∨ (a=3 ∧ b=2 ∧ c=0 ∧ d=1))) := by
  decide

theorem possibilities (p : Equiv.Perm (Fin 4)) :
    p*p=1 ∨
    ((p 0 ≠ 3 → p 1 ≠ 3 → p 3 ≠ 0 → p 3 ≠ 1 → p = turn ∨ p = turn⁻¹) ∧
     (p 0 ≠ 1 → p 1 ≠ 0 → p 2 ≠ 3 → p 3 ≠ 2 → p = cross ∨ p = cross⁻¹)) := by
  have a : ![p 0,p 1,p 2,p 3] = ⇑p := by funext i; fin_cases i <;> rfl
  have h := table (p 0) (p 1) (p 2) (p 3) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide))
  rw [a] at h
  rcases h with ⟨u,v,w,z⟩|⟨u,v⟩
  · left
    apply Equiv.ext; intro i
    fin_cases i
    exacts [u,v,w,z]
  right
  constructor
  · intro s t x y
    rcases u s t x y with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
    · left; apply Equiv.ext; intro i; fin_cases i; exacts [a,b,c,d]
    · right; apply Equiv.ext; intro i; fin_cases i; exacts [a,b,c,d]
  intro s t x y
  rcases v s t x y with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · left; apply Equiv.ext; intro i; fin_cases i; exacts [a,b,c,d]
  · right; apply Equiv.ext; intro i; fin_cases i; exacts [a,b,c,d]

end ClockNetwork.FourDates
