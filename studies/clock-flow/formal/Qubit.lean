import ClockFlow.Loop

/-! Commuting probes cannot read a permutation. Three quarter turns on a
single qubit can decide a comparison using only the existence of a mode. -/
noncomputable section
namespace ClockFlow
open Complex
variable {P E : Type*}

theorem blind (U : P → E → E) (comm : ∀ i j x, U i (U j x) = U j (U i x))
    {l r : List P} (h : List.Perm l r) (x : E) : run U l x = run U r x := by
  induction h generalizing x with
  | nil => rfl
  | cons i h ih => exact ih _
  | swap i j t => simp only [run, comm i j]
  | trans h k ih ik => exact (ih x).trans (ik x)

theorem scalar_blind [MulAction ℂ E] (z : P → ℂ)
    {l r : List P} (h : List.Perm l r) (x : E) :
    run (fun i y => z i • y) l x = run (fun i y => z i • y) r x :=
  blind _ (fun _ _ _ => smul_comm _ _ _) h x

/-- The calibrated detuning is P/b and c = ib, so the two faces are
x ± iPx. The gate iT squares to −1 when T squares to 1. -/
theorem quarter [AddCommGroup E] [Module ℂ E] (T : E →ₗ[ℂ] E)
    (hh : ∀ v, T (T v) = v) (x : E) :
    I • T (x - I • T x) = x + I • T x := by
  rw [map_sub, map_smul, hh, smul_sub, smul_smul, I_mul_I, neg_one_smul]
  abel

theorem quarter_onto [AddCommGroup E] [Module ℂ E] (T : E →ₗ[ℂ] E)
    (hh : ∀ v, T (T v) = v) (x : E) :
    let v := (2⁻¹ : ℂ) • (x + I • T x)
    v - I • T v = x := by
  intro v
  unfold v
  rw [map_smul, map_add, map_smul, hh, smul_comm I, smul_add I, smul_smul I I, I_mul_I]
  module

namespace Spin
abbrev Q := ℂ × ℂ

def X : Q →ₗ[ℂ] Q where
  toFun v := (v.2,v.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Y : Q →ₗ[ℂ] Q where
  toFun v := (-I*v.2,I*v.1)
  map_add' a b := by ext <;> simp [mul_add]
  map_smul' s a := by ext <;> simp [mul_left_comm, mul_comm]

def Z : Q →ₗ[ℂ] Q where
  toFun v := (v.1,-v.2)
  map_add' a b := by ext <;> simp [add_comm]
  map_smul' s a := by ext <;> simp

def ip (x y : Q) : ℂ := star x.1 * y.1 + star x.2 * y.2

theorem pauli (v w : Q) :
    (X (X v) = v ∧ Y (Y v) = v ∧ Z (Z v) = v) ∧
    ip (X v) w = ip v (X w) ∧ ip (Y v) w = ip v (Y w) ∧ ip (Z v) w = ip v (Z w) := by
  constructor
  · refine ⟨rfl,?_,?_⟩
    · ext <;> simp [Y, ← mul_assoc, I_mul_I]
    · ext <;> simp [Z]
  · simp [ip, X, Y, Z]
    constructor <;> ring

def turn (T : Q →ₗ[ℂ] Q) (v : Q) := I • T v

/-- The reference carries Z. The untouched contacts act as identity. -/
theorem opposite (v : Q) :
    turn Y (turn X (turn Z v)) = -v ∧ turn X (turn Y (turn Z v)) = v := by
  constructor <;> ext <;> simp [turn,X,Y,Z,← mul_assoc,I_mul_I]

theorem read_order (v : Q) :
    (turn Y (turn X (turn Z v)) = v ↔ v = 0) ∧ turn X (turn Y (turn Z v)) = v := by
  rw [(opposite v).1]
  refine ⟨⟨?_,fun h => by simp [h]⟩,(opposite v).2⟩
  intro h
  have e : (2 : ℂ) • v = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero, h]
  exact (smul_eq_zero.mp e).resolve_left two_ne_zero

end Spin
end ClockFlow
